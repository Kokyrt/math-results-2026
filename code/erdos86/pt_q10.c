#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

#define N 10
#define NV (1 << N) /* 1024 */
#define NE (N * (NV >> 1)) /* 5120 */
#define NR 20

static int8_t adjJ[NV][N];
static int nbr[NV][N];

static int8_t spin[NR][NV];
static int8_t field[NR][NV];
static int edges[NR];
static double temp[NR];
static uint64_t thresh[NR][12];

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
    int bad = 0;
    for (int i = 0; i < N; i++) {
        for (int j = i + 1; j < N; j++) {
            for (int x = 0; x < NV; x++) {
                if (((x >> i) & 1) || ((x >> j) & 1)) continue;
                int v1 = x, v2 = x ^ (1 << i), v3 = x ^ (1 << j);
                if (adjJ[v1][i] * adjJ[v2][j] * adjJ[v3][i] * adjJ[v1][j] != -1) bad++;
            }
        }
    }
    if (bad) { fprintf(stderr, "Unfrustrated squares: %d\n", bad); exit(1); }
}

static int compute_edges(int r) {
    int sum = 0;
    for (int x = 0; x < NV; x++) {
        int f = 0;
        for (int j = 0; j < N; j++) f += adjJ[x][j] * spin[r][nbr[x][j]];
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

static void save_best(const char *tag, int r, int e) {
    char fname[128];
    snprintf(fname, sizeof(fname), "pt_q10_best_%s.txt", tag);
    FILE *fp = fopen(fname, "w");
    if (!fp) return;
    fprintf(fp, "%d\n", e);
    for (int i = 0; i < NV; i++) {
        fprintf(fp, "%d%c", (int)spin[r][i], (i % 32 == 31) ? '\n' : ' ');
    }
    fclose(fp);
}

int main(int argc, char **argv) {
    int seed = (argc > 1) ? atoi(argv[1]) : 1;
    long long sweeps = (argc > 2) ? atoll(argv[2]) : 250000;
    double T_min = 0.25, T_max = 1.90;
    rng_state = (uint64_t)seed * 0x9e3779b97f4a7c15ULL + 0xbf58476d1ce4e5b9ULL;
    init_cube();

    for (int r = 0; r < NR; r++) {
        temp[r] = T_min * pow(T_max / T_min, (double)r / (double)(NR - 1));
        for (int d = 2; d <= 10; d += 2) {
            double p = exp(-(double)d / temp[r]);
            thresh[r][d] = (p >= 1.0) ? UINT64_MAX : (uint64_t)(p * 18446744073709551615.0);
        }
        for (int x = 0; x < NV; x++) spin[r][x] = (xorshift64() & 1) ? 1 : -1;
        edges[r] = compute_edges(r);
    }

    int global_best = 0;
    int rep_idx[NR];
    for (int r = 0; r < NR; r++) rep_idx[r] = r;
    char seed_tag[32];
    snprintf(seed_tag, sizeof(seed_tag), "s%d", seed);

    for (long long sw = 0; sw < sweeps; sw++) {
        for (int t = 0; t < NR; t++) {
            int r = rep_idx[t];
            for (int k = 0; k < 512; k++) {
                int x = (int)(xorshift64() & (NV - 1));
                int delta = -spin[r][x] * field[r][x];
                if (delta >= 0 || xorshift64() <= thresh[t][-delta]) {
                    flip_vertex(r, x);
                    edges[r] += delta;
                    if (edges[r] > global_best) {
                        global_best = edges[r];
                        if (global_best >= 3250) {
                            int chk = compute_edges(r);
                            printf("[s=%d sw=%lld] NEW BEST Q10: %d (chk=%d)\n", seed, sw, global_best, chk);
                            fflush(stdout);
                            save_best(seed_tag, r, chk);
                        }
                    }
                }
            }
        }
        int parity = sw & 1;
        for (int t = parity; t + 1 < NR; t += 2) {
            int r1 = rep_idx[t], r2 = rep_idx[t + 1];
            double arg = (1.0 / temp[t] - 1.0 / temp[t + 1]) * (double)(edges[r2] - edges[r1]);
            if (arg >= 0.0 || rand_double() < exp(arg)) {
                rep_idx[t] = r2;
                rep_idx[t + 1] = r1;
            }
        }
        if ((sw + 1) % 25000 == 0) {
            printf("[s=%d] sweep %lld/%lld best=%d (cold=%d warm=%d)\n",
                   seed, sw + 1, sweeps, global_best, edges[rep_idx[0]], edges[rep_idx[NR - 1]]);
            fflush(stdout);
        }
    }
    printf("[s=%d] DONE best=%d\n", seed, global_best);
    return 0;
}
