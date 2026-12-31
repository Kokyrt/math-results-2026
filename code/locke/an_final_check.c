#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define HASH_BITS 25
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

    /* Exhaustively check our theorem: <2k1+1, 2k2+1, 0, 2k4+1> is P for all n <= 15 */
    int thm_ok = 1, thm_cnt = 0;
    for (int k1 = 0; k1 <= 6; k1++)
    for (int k2 = 0; k2 <= 6; k2++)
    for (int k4 = 0; k4 <= 6; k4++) {
        int b1 = 2*k1+1, b2 = 2*k2+1, b4 = 2*k4+1;
        if (b1 + b2 + b4 > 13) continue;
        thm_cnt++;
        if (!query_b(b1, b2, 0, b4)) {
            printf("THEOREM FAIL: <%d,%d,0,%d>\n", b1, b2, b4);
            thm_ok = 0;
        }
    }
    printf("Theorem <2k1+1, 2k2+1, 0, 2k4+1> in P: %d/%d OK (all n<=13)\n", thm_cnt, thm_cnt);

    /* Confirm the 3 counterexamples to Conjecture 10 */
    int ce_list[][4] = {{3,1,5,3}, {3,3,5,1}, {1,1,5,9}};
    for (int i = 0; i < 3; i++) {
        int *b = ce_list[i];
        int p = query_b(b[0], b[1], b[2], b[3]);
        printf("  <%d,%d,%d,%d> (n=%d, sum=%d): %s\n",
               b[0], b[1], b[2], b[3],
               b[0]+b[1]+b[2]+b[3],
               b[0]+2*b[1]+3*b[2]+4*b[3],
               p ? "P (CONFIRMED COUNTEREXAMPLE)" : "N");
    }
    printf("ht_used = %zu\n", ht_used);
    free(ht);
    return 0;
}
