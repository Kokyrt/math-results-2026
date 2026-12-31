#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <unistd.h>
#include <sys/wait.h>

#define MAXK 16
#define MAXU 3000
#define MAXS (4 * MAXU + 16)

static uint64_t rng_state;

static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return rng_state = x;
}

static inline double rand_u01(void) {
    return (xorshift64() >> 11) * (1.0 / 9007199254740992.0);
}

static int cmp_int(const void *p, const void *q) {
    int a = *(const int *)p, b = *(const int *)q;
    return (a > b) - (a < b);
}

static int verify_b4(const int *a, int k, int *out_diam) {
    int seen[MAXS];
    memset(seen, 0, sizeof(seen));
    int mn = a[0], mx = a[0];
    for (int i = 0; i < k; i++) {
        if (a[i] < mn) mn = a[i];
        if (a[i] > mx) mx = a[i];
        for (int j = i + 1; j < k; j++)
            if (a[i] == a[j]) return -1;
    }
    int cols = 0;
    for (int i = 0; i < k; i++)
        for (int j = i; j < k; j++)
            for (int l = j; l < k; l++)
                for (int m = l; m < k; m++) {
                    int s = (a[i] - mn) + (a[j] - mn) + (a[l] - mn) + (a[m] - mn);
                    cols += seen[s];
                    seen[s]++;
                }
    if (out_diam) *out_diam = mx - mn;
    return cols;
}

static int build_counts(const int *a, int k, int16_t *cnt, int maxs) {
    memset(cnt, 0, (size_t)(maxs + 1) * sizeof(int16_t));
    int E = 0;
    for (int i = 0; i < k; i++)
        for (int j = i; j < k; j++)
            for (int l = j; l < k; l++)
                for (int m = l; m < k; m++)
                    E += cnt[a[i] + a[j] + a[l] + a[m]]++;
    return E;
}

// Remove all 4-multisets containing element v (at position idx, excluding idx from other elements)
static inline int remove_elem_b4(int16_t *cnt, const int *other, int mo, int v) {
    int dE = 0;
    int v2 = 2 * v, v3 = 3 * v;
    dE -= --cnt[4 * v];
    for (int i = 0; i < mo; i++) {
        int x = other[i];
        dE -= --cnt[v3 + x];
        dE -= --cnt[v2 + 2 * x];
        dE -= --cnt[v + 3 * x];
        int vx = v + x, v2x = v2 + x;
        for (int j = i + 1; j < mo; j++) {
            int y = other[j];
            dE -= --cnt[v2x + y];
            dE -= --cnt[vx + 2 * y];
            dE -= --cnt[vx + x + y];
            int vxy = vx + y;
            for (int l = j + 1; l < mo; l++) {
                dE -= --cnt[vxy + other[l]];
            }
        }
    }
    return dE;
}

static inline int add_elem_b4(int16_t *cnt, const int *other, int mo, int v) {
    int dE = 0;
    int v2 = 2 * v, v3 = 3 * v;
    dE += cnt[4 * v]++;
    for (int i = 0; i < mo; i++) {
        int x = other[i];
        dE += cnt[v3 + x]++;
        dE += cnt[v2 + 2 * x]++;
        dE += cnt[v + 3 * x]++;
        int vx = v + x, v2x = v2 + x;
        for (int j = i + 1; j < mo; j++) {
            int y = other[j];
            dE += cnt[v2x + y]++;
            dE += cnt[vx + 2 * y]++;
            dE += cnt[vx + x + y]++;
            int vxy = vx + y;
            for (int l = j + 1; l < mo; l++) {
                dE += cnt[vxy + other[l]]++;
            }
        }
    }
    return dE;
}

static void print_set(const char *prefix, const int *a, int k, int diam, int extra, int wid) {
    int tmp[MAXK];
    memcpy(tmp, a, (size_t)k * sizeof(int));
    qsort(tmp, (size_t)k, sizeof(int), cmp_int);
    int mn = tmp[0];
    printf("%s wid=%d k=%d diam=%d N=%d E=%d: {", prefix, wid, k, diam, diam + 1, extra);
    for (int i = 0; i < k; i++) printf("%d%s", tmp[i] - mn, (i + 1 == k) ? "}\n" : ", ");
    fflush(stdout);
}

static void worker_run(int wid, int k, int U, long long total_iters, uint64_t base_seed, double T_lo, double T_hi, int auto_shrink) {
    rng_state = base_seed + (uint64_t)wid * 0xBF58476D1CE4E5B9ULL + (uint64_t)U * 1315423911ULL;
    int a[MAXK], best_a[MAXK], other[MAXK];
    uint8_t used[MAXU + 1];
    int16_t cnt[MAXS];
    memset(used, 0, (size_t)(U + 1));

    a[0] = 0; used[0] = 1;
    a[k - 1] = U; used[U] = 1;
    for (int i = 1; i < k - 1; i++) {
        int v;
        do { v = 1 + (int)(xorshift64() % (uint64_t)(U - 1)); } while (used[v]);
        a[i] = v; used[v] = 1;
    }

    int E = build_counts(a, k, cnt, 4 * U);
    int bestE = E;
    memcpy(best_a, a, sizeof(int) * (size_t)k);

    double exp_lut[64];
    double T = T_hi;
    const long long cycle = 2000000LL;
    int mo = k - 1;
    int best_found_diam = 999999;

    for (long long it = 0; it < total_iters; it++) {
        if (E == 0) {
            int diam = 0;
            if (verify_b4(a, k, &diam) == 0) {
                if (diam < best_found_diam) {
                    best_found_diam = diam;
                    print_set("FOUND", a, k, diam, 0, wid);
                }
                if (!auto_shrink) return;
                // Shrink U and keep going!
                U = diam - 1;
                if (U < k) return;
                qsort(a, (size_t)k, sizeof(int), cmp_int);
                int mn = a[0];
                for (int i = 0; i < k; i++) a[i] -= mn;
                memset(used, 0, (size_t)(U + 1));
                for (int i = 0; i < k - 1; i++) {
                    if (a[i] >= U) a[i] = U - 1;
                    while (used[a[i]]) a[i] = 1 + (int)(xorshift64() % (uint64_t)(U - 1));
                    used[a[i]] = 1;
                }
                used[a[0]] = 0; a[0] = 0; used[0] = 1;
                a[k - 1] = U; used[U] = 1;
                E = build_counts(a, k, cnt, 4 * U);
                bestE = E;
                memcpy(best_a, a, sizeof(int) * (size_t)k);
                continue;
            }
        }
        if ((it & 2047) == 0) {
            double phase = (double)(it % cycle) / (double)cycle;
            T = T_hi * pow(T_lo / T_hi, phase);
            for (int d = 0; d < 64; d++) exp_lut[d] = exp(-(double)d / T);
        }

        int idx = 1 + (int)(xorshift64() % (uint64_t)(k - 2));
        int oldv = a[idx];
        uint64_t r = xorshift64();
        int newv;
        if ((r & 3) == 0) {
            int span = (E <= 4) ? 25 : 61;
            int step = (int)((r >> 4) % (uint64_t)span) - (span / 2);
            if (step == 0) step = 1;
            newv = oldv + step;
            if (newv <= 0 || newv >= U || used[newv]) {
                newv = 1 + (int)(xorshift64() % (uint64_t)(U - 1));
                while (used[newv]) { newv++; if (newv >= U) newv = 1; }
            }
        } else {
            newv = 1 + (int)(xorshift64() % (uint64_t)(U - 1));
            while (used[newv]) { newv++; if (newv >= U) newv = 1; }
        }

        int p = 0;
        for (int i = 0; i < k; i++) if (i != idx) other[p++] = a[i];

        int d1 = remove_elem_b4(cnt, other, mo, oldv);
        int d2 = add_elem_b4(cnt, other, mo, newv);
        int dE = d1 + d2;
        int accept = (dE <= 0);
        if (!accept && dE < 64) accept = (rand_u01() < exp_lut[dE]);
        if (accept) {
            E += dE;
            used[oldv] = 0; used[newv] = 1; a[idx] = newv;
            if (E < bestE) {
                bestE = E;
                memcpy(best_a, a, sizeof(int) * (size_t)k);
            }
        } else {
            remove_elem_b4(cnt, other, mo, newv);
            add_elem_b4(cnt, other, mo, oldv);
        }
    }
    if (best_found_diam == 999999) {
        print_set("FINAL", best_a, k, U, bestE, wid);
    }
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "Usage: %s k U total_iters nworkers [seed] [T_lo] [T_hi] [auto_shrink=0/1]\n", argv[0]);
        return 1;
    }
    int k = atoi(argv[1]);
    int U = atoi(argv[2]);
    long long iters = atoll(argv[3]);
    int nworkers = atoi(argv[4]);
    uint64_t seed = (argc > 5) ? (uint64_t)strtoull(argv[5], NULL, 10) : (uint64_t)time(NULL);
    double T_lo = (argc > 6) ? atof(argv[6]) : 0.16;
    double T_hi = (argc > 7) ? atof(argv[7]) : 0.75;
    int auto_shrink = (argc > 8) ? atoi(argv[8]) : 1;

    pid_t pids[16];
    if (nworkers > 16) nworkers = 16;
    for (int w = 0; w < nworkers; w++) {
        pid_t pid = fork();
        if (pid == 0) {
            worker_run(w, k, U, iters, seed, T_lo, T_hi, auto_shrink);
            _exit(0);
        }
        pids[w] = pid;
    }
    for (int w = 0; w < nworkers; w++) waitpid(pids[w], NULL, 0);
    return 0;
}
