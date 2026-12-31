#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

#define N 9
#define NV (1 << N) /* 512 */
#define NE (N * (NV >> 1)) /* 2304 */
#define NF ((N * (N - 1) / 2) * (NV >> 2)) /* 4608 */

static int eu[NE], ev[NE], edir[NE];
static int edge_id[NV][N];
static int edge_faces[NE][N - 1]; /* each edge is in 8 squares */
static int face_edges[NF][4];

static uint8_t in_edge[NE];
static uint8_t face_cnt[NF];
static int cur_edges = 0;
static int cur_viol = 0;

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

static void init_q9(void) {
    memset(edge_id, -1, sizeof(edge_id));
    int e = 0;
    for (int x = 0; x < NV; x++) {
        for (int d = 0; d < N; d++) {
            int y = x ^ (1 << d);
            if (x < y) {
                eu[e] = x;
                ev[e] = y;
                edir[e] = d;
                edge_id[x][d] = e;
                edge_id[y][d] = e;
                e++;
            }
        }
    }
    if (e != NE) { fprintf(stderr, "NE mismatch\n"); exit(1); }

    int ef_len[NE] = {0};
    int f = 0;
    for (int i = 0; i < N; i++) {
        for (int j = i + 1; j < N; j++) {
            for (int x = 0; x < NV; x++) {
                if (((x >> i) & 1) || ((x >> j) & 1)) continue;
                int v1 = x;
                int v2 = x ^ (1 << i);
                int v3 = x ^ (1 << j);
                int e0 = edge_id[v1][i];
                int e1 = edge_id[v2][j];
                int e2 = edge_id[v3][i];
                int e3 = edge_id[v1][j];
                face_edges[f][0] = e0;
                face_edges[f][1] = e1;
                face_edges[f][2] = e2;
                face_edges[f][3] = e3;
                edge_faces[e0][ef_len[e0]++] = f;
                edge_faces[e1][ef_len[e1]++] = f;
                edge_faces[e2][ef_len[e2]++] = f;
                edge_faces[e3][ef_len[e3]++] = f;
                f++;
            }
        }
    }
    if (f != NF) { fprintf(stderr, "NF mismatch\n"); exit(1); }
}

static void recompute_state(void) {
    cur_edges = 0;
    cur_viol = 0;
    for (int e = 0; e < NE; e++) cur_edges += in_edge[e];
    for (int f = 0; f < NF; f++) {
        int c = in_edge[face_edges[f][0]] + in_edge[face_edges[f][1]]
              + in_edge[face_edges[f][2]] + in_edge[face_edges[f][3]];
        face_cnt[f] = (uint8_t)c;
        if (c == 4) cur_viol++;
    }
}

static void load_from_spins(const char *path) {
    FILE *fp = fopen(path, "r");
    if (!fp) { fprintf(stderr, "Cannot open %s\n", path); exit(1); }
    int e_hdr;
    if (fscanf(fp, "%d", &e_hdr) != 1) exit(1);
    int sp[NV];
    for (int i = 0; i < NV; i++) {
        if (fscanf(fp, "%d", &sp[i]) != 1) exit(1);
    }
    fclose(fp);
    for (int e = 0; e < NE; e++) {
        int u = eu[e], d = edir[e], v = ev[e];
        int lower = u & ((1 << d) - 1);
        int J = (__builtin_popcount(lower) & 1) ? -1 : 1;
        in_edge[e] = (J * sp[u] * sp[v] == 1) ? 1 : 0;
    }
    recompute_state();
}

static void save_edges(const char *fname) {
    FILE *fp = fopen(fname, "w");
    if (!fp) return;
    fprintf(fp, "%d\n", cur_edges);
    for (int e = 0; e < NE; e++) {
        if (in_edge[e]) fprintf(fp, "%d %d\n", eu[e], ev[e]);
    }
    fclose(fp);
}

static inline int delta_viol_add(int e) {
    int dv = 0;
    for (int k = 0; k < N - 1; k++) {
        if (face_cnt[edge_faces[e][k]] == 3) dv++;
    }
    return dv;
}
static inline int delta_viol_rem(int e) {
    int dv = 0;
    for (int k = 0; k < N - 1; k++) {
        if (face_cnt[edge_faces[e][k]] == 4) dv--;
    }
    return dv;
}
static inline void toggle_edge(int e) {
    if (in_edge[e]) {
        in_edge[e] = 0;
        cur_edges--;
        for (int k = 0; k < N - 1; k++) {
            int f = edge_faces[e][k];
            if (face_cnt[f] == 4) cur_viol--;
            face_cnt[f]--;
        }
    } else {
        in_edge[e] = 1;
        cur_edges++;
        for (int k = 0; k < N - 1; k++) {
            int f = edge_faces[e][k];
            face_cnt[f]++;
            if (face_cnt[f] == 4) cur_viol++;
        }
    }
}

int main(int argc, char **argv) {
    const char *spin_file = (argc > 1) ? argv[1] : "pt_q9_1532_s11_sw9445.txt";
    int seed = (argc > 2) ? atoi(argv[2]) : 1;
    int restarts = (argc > 3) ? atoi(argv[3]) : 100;
    long long steps = (argc > 4) ? atoll(argv[4]) : 5000000;
    rng_state = (uint64_t)seed * 0x9e3779b97f4a7c15ULL + 0xbf58476d1ce4e5b9ULL;

    init_q9();
    load_from_spins(spin_file);
    printf("Loaded %s: edges=%d viol=%d\n", spin_file, cur_edges, cur_viol);

    int best_valid = (cur_viol == 0) ? cur_edges : 0;
    int best_viol_at_1533 = 999999;

    /* Penalty SA: minimize E = lambda * viol - edges */
    for (int r = 0; r < restarts; r++) {
        load_from_spins(spin_file);
        /* Perturb slightly by toggling a few random edges to escape 1532 basin */
        int perturb = (r % 5) * 4;
        for (int p = 0; p < perturb; p++) {
            toggle_edge((int)(xorshift64() % NE));
        }
        double lam = 0.65 + 0.15 * (r % 4);
        double T_start = 0.6 + 0.2 * (r % 3);
        double T_end = 0.04;
        double ratio = pow(T_end / T_start, 1.0 / (double)steps);
        double T = T_start;

        for (long long s = 0; s < steps; s++) {
            int e = (int)(xorshift64() % NE);
            int d_edges = in_edge[e] ? -1 : 1;
            int d_viol  = in_edge[e] ? delta_viol_rem(e) : delta_viol_add(e);
            double d_cost = lam * (double)d_viol - (double)d_edges;
            if (d_cost <= 0.0 || rand_double() < exp(-d_cost / T)) {
                toggle_edge(e);
                if (cur_viol == 0 && cur_edges > best_valid) {
                    best_valid = cur_edges;
                    char fname[128];
                    snprintf(fname, sizeof(fname), "RECORD_q9_%d_s%d_r%d.txt", cur_edges, seed, r);
                    save_edges(fname);
                    printf("*** WORLD RECORD GENERAL Q9: %d edges (C4-free!) saved to %s ***\n", cur_edges, fname);
                    fflush(stdout);
                }
                if (cur_edges >= 1533 && cur_viol < best_viol_at_1533) {
                    best_viol_at_1533 = cur_viol;
                    printf("[s=%d r=%d] edges=%d min_viol=%d\n", seed, r, cur_edges, cur_viol);
                    fflush(stdout);
                }
            }
            T *= ratio;
        }
        if ((r + 1) % 20 == 0) {
            printf("[s=%d] progress %d/%d best_valid=%d best_viol@>=1533=%d (last: e=%d v=%d)\n",
                   seed, r + 1, restarts, best_valid, best_viol_at_1533, cur_edges, cur_viol);
            fflush(stdout);
        }
    }
    printf("[s=%d] DONE best_valid=%d best_viol@>=1533=%d\n", seed, best_valid, best_viol_at_1533);
    return 0;
}
