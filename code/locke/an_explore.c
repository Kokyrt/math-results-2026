#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define HASH_BITS 24
#define HASH_SIZE (1ULL << HASH_BITS)
#define HASH_MASK (HASH_SIZE - 1)

typedef struct {
    uint64_t lo;
    uint64_t hi;
    int8_t val; /* 0=unvisited, 1=P, 2=N */
} Entry;

static Entry *ht;
static size_t ht_used = 0;

static inline uint64_t hash_key(uint64_t lo, uint64_t hi) {
    uint64_t h = lo ^ (hi * 0x9e3779b97f4a7c15ULL + 0xbf58476d1ce4e5b9ULL);
    h ^= h >> 30; h *= 0xbf58476d1ce4e5b9ULL;
    h ^= h >> 27; h *= 0x94d049bb133111ebULL;
    h ^= h >> 31;
    return h;
}

static inline void pack(const int *a, int n, uint64_t *lo, uint64_t *hi) {
    *lo = 0; *hi = 0;
    for (int i = 0; i < n; i++) {
        uint64_t v = (uint64_t)a[i];
        int bit = i * 6;
        if (bit < 60) *lo |= v << bit;
        else *hi |= v << (bit - 60);
    }
}

static int ht_get(uint64_t lo, uint64_t hi) {
    uint64_t idx = hash_key(lo, hi) & HASH_MASK;
    while (1) {
        if (ht[idx].val == 0) return 0;
        if (ht[idx].lo == lo && ht[idx].hi == hi) return ht[idx].val;
        idx = (idx + 1) & HASH_MASK;
    }
}

static void ht_set(uint64_t lo, uint64_t hi, int8_t val) {
    uint64_t idx = hash_key(lo, hi) & HASH_MASK;
    while (1) {
        if (ht[idx].val == 0) {
            ht[idx].lo = lo; ht[idx].hi = hi; ht[idx].val = val;
            ht_used++;
            return;
        }
        if (ht[idx].lo == lo && ht[idx].hi == hi) {
            ht[idx].val = val;
            return;
        }
        idx = (idx + 1) & HASH_MASK;
    }
}

static inline void insert_sorted(int *dst, const int *src, int n, int val) {
    int i = 0;
    while (i < n && src[i] < val) { dst[i] = src[i]; i++; }
    dst[i] = val;
    for (int j = i; j < n; j++) dst[j + 1] = src[j];
}

static int is_mirror(const int *a, int n) {
    if (n & 1) return 0;
    for (int i = 0; i < n; i += 2) if (a[i] != a[i+1]) return 0;
    return 1;
}

static int is_P(const int *a, int n) {
    if (n == 0) return 1;
    if (n == 1) return 0;
    if (n == 2) return (a[0] == a[1]);
    if (is_mirror(a, n)) return 1;

    uint64_t lo, hi;
    pack(a, n, &lo, &hi);
    int cached = ht_get(lo, hi);
    if (cached) return (cached == 1);

    int child[24], tmp[24];
    for (int i = 0; i < n; i++) {
        if (i > 0 && a[i] == a[i-1]) continue;
        int m = 0;
        for (int j = 0; j < n; j++) if (j != i) tmp[m++] = a[j];
        if (is_P(tmp, m)) { ht_set(lo, hi, 2); return 0; }
        for (int v = 1; v < a[i]; v++) {
            insert_sorted(child, tmp, m, v);
            if (is_P(child, m + 1)) { ht_set(lo, hi, 2); return 0; }
        }
    }
    for (int i = 0; i < n; i++) {
        if (i > 0 && a[i] == a[i-1]) continue;
        for (int j = i + 1; j < n; j++) {
            if (j > i + 1 && a[j] == a[j-1]) continue;
            int m = 0;
            for (int k = 0; k < n; k++) if (k != i && k != j) tmp[m++] = a[k];
            insert_sorted(child, tmp, m, a[i] + a[j]);
            if (is_P(child, m + 1)) { ht_set(lo, hi, 2); return 0; }
        }
    }
    ht_set(lo, hi, 1);
    return 1;
}

static void print_arr(const int *a, int n) {
    printf("[");
    for (int i = 0; i < n; i++) {
        if (i) printf(",");
        printf("%d", a[i]);
    }
    printf("]");
}

static int found_even_nonmirror = 0;

static void check_partitions(int rem, int min_v, int *a, int n) {
    if (rem == 0) {
        if (!is_mirror(a, n) && is_P(a, n)) {
            printf("EVEN NON-MIRROR P-POSITION: ");
            print_arr(a, n);
            printf("\n");
            fflush(stdout);
            found_even_nonmirror++;
        }
        return;
    }
    for (int v = min_v; v <= rem; v++) {
        a[n] = v;
        check_partitions(rem - v, v, a, n + 1);
    }
}

int main(void) {
    ht = (Entry *)calloc(HASH_SIZE, sizeof(Entry));
    if (!ht) { fprintf(stderr, "OOM\n"); return 1; }

    /* Part 1: check winning moves for <2k1+1, 2k2+1, 2k3+1, 2k4+1> */
    printf("=== Winning moves for <2k1+1, 2k2+1, 2k3+1, 2k4+1> ===\n");
    for (int k1 = 0; k1 <= 1; k1++)
    for (int k2 = 0; k2 <= 1; k2++)
    for (int k3 = 0; k3 <= 1; k3++)
    for (int k4 = 0; k4 <= 1; k4++) {
        int b[5] = {0, 2*k1+1, 2*k2+1, 2*k3+1, 2*k4+1};
        int a[24], n = 0;
        for (int h = 1; h <= 4; h++)
            for (int c = 0; c < b[h]; c++) a[n++] = h;
        printf("<%d,%d,%d,%d>: ", b[1], b[2], b[3], b[4]);
        int wins = 0;
        int child[24], tmp[24];
        for (int i = 0; i < n; i++) {
            if (i > 0 && a[i] == a[i-1]) continue;
            int m = 0;
            for (int j = 0; j < n; j++) if (j != i) tmp[m++] = a[j];
            if (is_P(tmp, m)) {
                printf("rem(%d)->", a[i]); print_arr(tmp, m); printf(" "); wins++;
            }
            for (int v = 1; v < a[i]; v++) {
                insert_sorted(child, tmp, m, v);
                if (is_P(child, m + 1)) {
                    printf("%d->%d ", a[i], v); wins++;
                }
            }
        }
        for (int i = 0; i < n; i++) {
            if (i > 0 && a[i] == a[i-1]) continue;
            for (int j = i + 1; j < n; j++) {
                if (j > i + 1 && a[j] == a[j-1]) continue;
                int m = 0;
                for (int k = 0; k < n; k++) if (k != i && k != j) tmp[m++] = a[k];
                insert_sorted(child, tmp, m, a[i] + a[j]);
                if (is_P(child, m + 1)) {
                    printf("(%d+%d)->%d ", a[i], a[j], a[i]+a[j]); wins++;
                }
            }
        }
        printf(" (total wins=%d)\n", wins);
    }

    /* Part 2: Check even-sum non-mirror P-positions */
    printf("\n=== Searching for even-sum non-mirror P-positions ===\n");
    int a[32];
    for (int s = 2; s <= 18; s += 2) {
        check_partitions(s, 1, a, 0);
        printf("Checked sum=%d (found=%d, ht_used=%zu)\n", s, found_even_nonmirror, ht_used);
        fflush(stdout);
    }
    free(ht);
    return 0;
}
