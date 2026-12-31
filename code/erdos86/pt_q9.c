#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

#define N 9
#define NV (1 << N) /* 512 */
#define NE (N * (NV >> 1)) /* 2304 */
#define NR 20 /* replicas */

static int8_t adjJ[NV][N];
static int nbr[NV][N];

static int8_t spin[NR][NV];
static int8_t field[NR][NV];
static int edges[NR];
static double temp[NR];
static uint64_t thresh[NR][10];

static uint64_t rng_state;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return rng_state = x;
}
static inline double rand_double(void) {
    return (xorshift64() >> 11) * (1.0 / 9007199254740992.0);
}

static void init_cube(void) {
    for (int x = 0; x < NV; x++) {
        for (int j = 0; j < N; j++) {
            nbr[x][j] = x ^ (1 << j);
            int lower = x & ((1 << j) - 1);
            adjJ[x][j] = (__builtin_popcount(lower) & 1) ? -1 : 1;
        }
    }
}

static int compute_edges(int r) {
    int sum = 0;
    for (int x = 0; x < NV; x++) {
        int f = 0;
        for (int j = 0; j < N; j++) {
            f += adjJ[x][j] * spin[r][nbr[x][j]];
        }
        field[r][x] = (int8_t)f;
        sum += spin[r][x] * f;
    }
    return (NE + sum / 2) / 2;
}

static inline void flip_vertex(int r, int x) {
    int8_t new_s = -spin[r][x];
    int8_t ds = 2 * new_s;
    spin[r][x] = new_s;
    for (int j = 0; j < N; j++) {
        field[r][nbr[x][j]] += adjJ[x][j] * ds;
    }
}

static void print_and_save(const char *tag, int r, int e) {
    int cnt[10] = {0}; /* index (u + 9)/2 */
    for (int x = 0; x < NV; x++) {
        int u = spin[r][x] * field[r][x];
        cnt[(u + 9) / 2]++;
    }
    printf("[%s] E=%d | u dist:", tag, e);
    for (int u = -9; u <= 9; u += 2) {
        if (cnt[(u + 9) / 2]) printf(" %+d:%d", u, cnt[(u + 9) / 2]);
    }
    printf("\n");
    fflush(stdout);

    if (e >= 1532) {
        char fname[128];
        snprintf(fname, sizeof(fname), "pt_q9_%d_%s.txt", e, tag);
        FILE *fp = fopen(fname, "w");
        if (fp) {
            fprintf(fp, "%d\n", e);
            for (int i = 0; i < NV; i++) {
                fprintf(fp, "%d%c", (int)spin[r][i], (i % 32 == 31) ? '\n' : ' ');
            }
            fclose(fp);
        }
    }
}

int main(int argc, char **argv) {
    int seed = (argc > 1) ? atoi(argv[1]) : 1;
    long long sweeps = (argc > 2) ? atoll(argv[2]) : 500000;
    double T_min = 0.22, T_max = 1.60;
    rng_state = (uint64_t)seed * 0x9e3779b97f4a7c15ULL + 0xbf58476d1ce4e5b9ULL;
    init_cube();

    for (int r = 0; r < NR; r++) {
        temp[r] = T_min * pow(T_max / T_min, (double)r / (double)(NR - 1));
        for (int d = 1; d <= 9; d += 2) {
            double p = exp(-(double)d / temp[r]);
            thresh[r][d] = (p >= 1.0) ? UINT64_MAX : (uint64_t)(p * 18446744073709551615.0);
        }
        for (int x = 0; x < NV; x++) {
            spin[r][x] = (xorshift64() & 1) ? 1 : -1;
        }
        edges[r] = compute_edges(r);
    }

    int global_best = 0;
    int saved_1532 = 0;
    int rep_idx[NR];
    for (int r = 0; r < NR; r++) rep_idx[r] = r;

    for (long long sw = 0; sw < sweeps; sw++) {
        for (int t = 0; t < NR; t++) {
            int r = rep_idx[t];
            for (int k = 0; k < 256; k++) {
                int x = (int)(xorshift64() & (NV - 1));
                int delta = -spin[r][x] * field[r][x];
                if (delta >= 0 || xorshift64() <= thresh[t][-delta]) {
                    flip_vertex(r, x);
                    edges[r] += delta;
                    if (edges[r] > global_best) {
                        global_best = edges[r];
                        char tag[64];
                        snprintf(tag, sizeof(tag), "s%d_sw%lld", seed, sw);
                        print_and_save(tag, r, global_best);
                        if (global_best > 1532) {
                            printf("*** NEW WORLD RECORD CANDIDATE: %d ***\n", global_best);
                            fflush(stdout);
                        }
                    } else if (edges[r] == 1532 && saved_1532 < 3) {
                        saved_1532++;
                        char tag[64];
                        snprintf(tag, sizeof(tag), "s%d_sw%lld_dup%d", seed, sw, saved_1532);
                        print_and_save(tag, r, 1532);
                    }
                }
            }
        }
        /* Replica exchange */
        int parity = sw & 1;
        for (int t = parity; t + 1 < NR; t += 2) {
            int r1 = rep_idx[t];
            int r2 = rep_idx[t + 1];
            int de = edges[r2] - edges[r1];
            /* Accept swap with min(1, exp((beta1 - beta2) * (E2 - E1))) */
            double arg = (1.0 / temp[t] - 1.0 / temp[t + 1]) * (double)de;
            if (arg >= 0.0 || rand_double() < exp(arg)) {
                rep_idx[t] = r2;
                rep_idx[t + 1] = r1;
            }
        }
        if ((sw + 1) % 50000 == 0) {
            printf("[s=%d] sweep %lld/%lld best=%d (cold=%d warm=%d)\n",
                   seed, sw + 1, sweeps, global_best, edges[rep_idx[0]], edges[rep_idx[NR - 1]]);
            fflush(stdout);
        }
    }
    printf("[s=%d] DONE best=%d\n", seed, global_best);
    return 0;
}
