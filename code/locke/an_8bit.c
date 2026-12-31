#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/*
 * Exact Amalgamation Nim P-position solver using sorted uint8_t array of up to 16 heaps
 * (each heap <= 255). Fits in 128 bits (two uint64_t).
 */
#define HASH_BITS 25
#define HASH_SIZE (1ULL << HASH_BITS)
#define HASH_MASK (HASH_SIZE - 1)

typedef struct {
    uint64_t lo;
    uint64_t hi;
    int8_t val; /* 0=empty, 1=P, 2=N */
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
    uint8_t buf[16] = {0};
    for (int i = 0; i < n; i++) buf[i] = (uint8_t)a[i];
    memcpy(lo, buf, 8);
    memcpy(hi, buf + 8, 8);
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

static int quick_check(const int *a, int n) {
    if (n == 0) return 1;
    if (n == 1) return 2;
    if (n == 2) return (a[0] == a[1]) ? 1 : 2;

    int odds[4], nodd = 0;
    for (int i = 0; i < n; ) {
        int j = i;
        while (j < n && a[j] == a[i]) j++;
        if ((j - i) & 1) {
            if (nodd < 4) odds[nodd] = a[i];
            nodd++;
        }
        i = j;
    }
    if (nodd == 0) return 1;
    if (nodd == 1 || nodd == 2) return 2;
    if (nodd == 3 && odds[0] + odds[1] == odds[2]) return 2;
    return 0;
}

static int is_P(const int *a, int n) {
    int q = quick_check(a, n);
    if (q) return (q == 1);

    uint64_t lo, hi;
    pack(a, n, &lo, &hi);
    int cached = ht_get(lo, hi);
    if (cached) return (cached == 1);

    int child[20], tmp[20];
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
    int a[20], n = 0;
    for (int i = 0; i < b1; i++) a[n++] = 1;
    for (int i = 0; i < b2; i++) a[n++] = 2;
    for (int i = 0; i < b3; i++) a[n++] = 3;
    for (int i = 0; i < b4; i++) a[n++] = 4;
    return is_P(a, n);
}

int main(void) {
    ht = (Entry *)calloc(HASH_SIZE, sizeof(Entry));
    if (!ht) { fprintf(stderr, "OOM\n"); return 1; }

    /* Verify the 3 counterexamples found earlier with 8-bit heap packing */
    printf("Re-verifying with 8-bit packing:\n");
    printf("  <3,1,5,3>: %s\n", query_b(3,1,5,3) ? "P" : "N");
    printf("  <3,3,5,1>: %s\n", query_b(3,3,5,1) ? "P" : "N");
    printf("  <1,1,5,9>: %s\n", query_b(1,1,5,9) ? "P" : "N");

    /* Check n=16 more carefully around b3=5 */
    printf("\nGrid for b3=5 (b1,b2,b4 odd, n<=16):\n");
    for (int b4 = 1; b4 <= 9; b4 += 2) {
        printf("b3=5, b4=%d:\n    ", b4);
        for (int b2 = 1; b2 <= 9; b2 += 2) printf("b2=%d ", b2);
        printf("\n");
        for (int b1 = 1; b1 <= 9; b1 += 2) {
            printf("b1=%d ", b1);
            for (int b2 = 1; b2 <= 9; b2 += 2) {
                if (b1+b2+5+b4 <= 16)
                    printf("  %c  ", query_b(b1,b2,5,b4) ? 'P' : '.');
                else
                    printf("     ");
            }
            printf("\n");
        }
    }

    printf("\nGrid for b3=7 (b1,b2,b4 odd, n<=16):\n");
    for (int b4 = 1; b4 <= 7; b4 += 2) {
        printf("b3=7, b4=%d:\n    ", b4);
        for (int b2 = 1; b2 <= 7; b2 += 2) printf("b2=%d ", b2);
        printf("\n");
        for (int b1 = 1; b1 <= 7; b1 += 2) {
            printf("b1=%d ", b1);
            for (int b2 = 1; b2 <= 7; b2 += 2) {
                if (b1+b2+7+b4 <= 16)
                    printf("  %c  ", query_b(b1,b2,7,b4) ? 'P' : '.');
                else
                    printf("     ");
            }
            printf("\n");
        }
    }

    printf("ht_used = %zu\n", ht_used);
    free(ht);
    return 0;
}
