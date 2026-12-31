#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static int cmp_i64(const void *p, const void *q) {
    int64_t a = *(const int64_t *)p;
    int64_t b = *(const int64_t *)q;
    return (a > b) - (a < b);
}

static int64_t check_b4_sort(const int64_t *A, int k, int64_t *out_total) {
    int64_t cap = (int64_t)k * (k + 1) * (k + 2) * (k + 3) / 24;
    int64_t *sums = (int64_t *)malloc((size_t)cap * sizeof(int64_t));
    if (!sums) { fprintf(stderr, "OOM\n"); exit(1); }
    int64_t n = 0;
    for (int i = 0; i < k; i++) {
        for (int j = i; j < k; j++) {
            for (int l = j; l < k; l++) {
                for (int m = l; m < k; m++) {
                    sums[n++] = A[i] + A[j] + A[l] + A[m];
                }
            }
        }
    }
    qsort(sums, (size_t)n, sizeof(int64_t), cmp_i64);
    int64_t dups = 0;
    for (int64_t i = 1; i < n; i++) {
        if (sums[i] == sums[i - 1]) dups++;
    }
    free(sums);
    *out_total = n;
    return dups;
}

int main(void) {
    const int64_t w7[]  = {0, 8, 14, 129, 158, 214, 219};
    const int64_t w8[]  = {0, 2, 9, 175, 386, 403, 452, 489};
    const int64_t w9[]  = {0, 4, 5, 215, 277, 398, 958, 977, 1027};
    const int64_t w10[] = {0, 81, 270, 599, 1477, 1722, 1740, 1913, 2052, 2065};

    struct { int k; const int64_t *A; int64_t diam; } tests[] = {
        {7, w7, 219},
        {8, w8, 489},
        {9, w9, 1027},
        {10, w10, 2065},
    };
    int nt = 4;
    int all_ok = 1;
    for (int t = 0; t < nt; t++) {
        int k = tests[t].k;
        const int64_t *A = tests[t].A;
        int strict_ok = 1;
        for (int i = 1; i < k; i++) if (A[i] <= A[i - 1]) strict_ok = 0;
        int64_t d = A[k - 1] - A[0];
        int64_t total = 0;
        int64_t dups = check_b4_sort(A, k, &total);
        int ok = (strict_ok && d == tests[t].diam && dups == 0);
        if (!ok) all_ok = 0;
        // Negative control: A[1] + 1
        int64_t bad[16];
        for (int i = 0; i < k; i++) bad[i] = A[i];
        bad[1] += 1;
        int64_t bt = 0;
        int64_t bdups = check_b4_sort(bad, k, &bt);
        printf("C_VERIFY k=%d: diam=%lld R4^-1<=%lld sums=%lld dups=%lld status=%s (neg_ctrl_dups=%lld)\n",
               k, (long long)d, (long long)(d + 1), (long long)total, (long long)dups,
               ok ? "PASS" : "FAIL", (long long)bdups);
    }
    if (!all_ok) return 1;
    printf("ALL C INT64 SORT-BASED CHECKS PASSED.\n");
    return 0;
}
