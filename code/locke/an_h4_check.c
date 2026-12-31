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
    int8_t val;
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

static int query_b(int b1, int b2, int b3, int b4) {
    int a[24], n = 0;
    for (int i = 0; i < b1; i++) a[n++] = 1;
    for (int i = 0; i < b2; i++) a[n++] = 2;
    for (int i = 0; i < b3; i++) a[n++] = 3;
    for (int i = 0; i < b4; i++) a[n++] = 4;
    return is_P(a, n);
}

int main(void) {
    ht = (Entry *)calloc(HASH_SIZE, sizeof(Entry));
    if (!ht) { fprintf(stderr, "OOM\n"); return 1; }

    /* First check Conjecture 10 for n <= 14 */
    printf("Checking Conjecture 10 for n <= 14:\n");
    int ce = 0, tested = 0;
    for (int n = 4; n <= 14; n += 2) {
        for (int b1 = 1; b1 <= n; b1 += 2)
        for (int b2 = 1; b2 <= n - b1; b2 += 2)
        for (int b3 = 1; b3 <= n - b1 - b2; b3 += 2) {
            int b4 = n - b1 - b2 - b3;
            if (b4 < 1 || (b4 % 2) == 0) continue;
            tested++;
            if (query_b(b1, b2, b3, b4)) {
                printf("COUNTEREXAMPLE TO CONJECTURE 10: <%d,%d,%d,%d>\n", b1, b2, b3, b4);
                ce++;
            }
        }
        printf("  n=%d done (tested=%d, ce=%d, ht_used=%zu)\n", n, tested, ce, ht_used);
        fflush(stdout);
    }

    /* Now check P-positions of <2k1+1, 2k2+1, 2, 2k4+1> (i.e. b3=2) for b1,b2,b4 <= 5 */
    printf("\n=== Detailed grid for 1101 with b3=2 (P or N) ===\n");
    for (int b4 = 1; b4 <= 5; b4 += 2) {
        printf("b3=2, b4=%d:\n", b4);
        printf("     ");
        for (int b2 = 1; b2 <= 5; b2 += 2) printf("b2=%d ", b2);
        printf("\n");
        for (int b1 = 1; b1 <= 5; b1 += 2) {
            printf("b1=%d ", b1);
            for (int b2 = 1; b2 <= 5; b2 += 2) {
                if (b1+b2+2+b4 <= 15)
                    printf("  %c  ", query_b(b1, b2, 2, b4) ? 'P' : '.');
                else printf("  ?  ");
            }
            printf("\n");
        }
    }

    printf("\n=== Detailed grid for 0111 with b1=0 (P or N) ===\n");
    for (int b4 = 1; b4 <= 5; b4 += 2) {
        printf("b1=0, b4=%d:\n", b4);
        printf("     ");
        for (int b2 = 1; b2 <= 5; b2 += 2) printf("b2=%d ", b2);
        printf("\n");
        for (int b3 = 1; b3 <= 5; b3 += 2) {
            printf("b3=%d ", b3);
            for (int b2 = 1; b2 <= 5; b2 += 2) {
                if (b2+b3+b4 <= 15)
                    printf("  %c  ", query_b(0, b2, b3, b4) ? 'P' : '.');
                else printf("  ?  ");
            }
            printf("\n");
        }
    }
    free(ht);
    return 0;
}
