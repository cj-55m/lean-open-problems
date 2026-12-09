#include <stdint.h>
#include <string.h>
typedef uint64_t Word;
enum { E = 12650, W = 198 };
static int width, blocks, nr, quota, nodes;
static const int *rows;
static const Word *up;
static int cost[E];

static int has(const Word *p, int e) {
    return (p[e/64] >> (e%64)) & 1;
}
static int visit(const Word *p, Word *required, const int *in, int count_in) {
    if (++nodes > 30000) return 0;
    Word pool[W], forced[W], child[W], need[W];
    int best[6], size, active[count_in ? count_in : 1];
    memcpy(pool, p, width * sizeof(Word));
    memcpy(active, in, count_in * sizeof(int));

    for (;;) {
        int slack = -quota, changed = 0;
        int best_min = -1, best_sum = -1, keep = 0;
        size = 0;
        for (int w = 0; w < width; ++w) {
            if (required[w] & ~pool[w]) return 1;
            slack += __builtin_popcountll(pool[w]);
            forced[w] = 0;
        }
        if (slack < 0) return 1;
        memset(cost, 0xff, sizeof(cost));
        for (int r = 0; r < count_in; ++r) {
            const int *row = rows + active[r]*blocks;
            int j = 0;
            for (; j < blocks; ++j)
                if (!has(pool,row[j]) || has(forced,row[j])) break;
            if (j < blocks) continue;
            active[keep++] = active[r];

            int opts[6], count = 0, least = E+1, total = 0;
            for (j = 0; j < blocks; ++j) {
                int e = row[j], c = cost[e];
                if (c < 0) {
                    c = 0;
                    for (int w = e/64; w < width && c <= slack; ++w) {
                        Word loss = pool[w] & up[e*width+w];
                        if (loss & required[w]) { c = E+1; break; }
                        c += __builtin_popcountll(loss);
                    }
                    cost[e] = c;
                }
                if (c > slack) continue;
                opts[count++] = e;
                if (c < least) least = c;
                total += c;
            }
            if (!count) return 1;
            if (count == 1) {
                int e = opts[0];
                for (int w = e/64; w < width; ++w)
                    forced[w] |= up[e*width+w];
                changed = 1;
            } else if (least > best_min || (least == best_min &&
                       (count < size || (count == size && total > best_sum)))) {
                best_min = least;
                best_sum = total;
                size = count;
                memcpy(best, opts, count * sizeof(int));
            }
        }
        count_in = keep;
        if (!changed) break;
        for (int w = 0; w < width; ++w) pool[w] &= ~forced[w];
    }

    if (!size) return 0;
    for (int i = 0; i < size; ++i)
        for (int j = i+1; j < size; ++j)
            if (cost[best[j]] < cost[best[i]] ||
                (cost[best[j]] == cost[best[i]] && best[j] < best[i])) {
                int t = best[i]; best[i] = best[j]; best[j] = t;
            }
    for (int i = 0; i < size; ++i) {
        int e = best[i];
        for (int w = 0; w < width; ++w) {
            child[w] = pool[w] & ~up[e*width+w];
            need[w] = required[w];
        }
        if (!visit(child, need, active, count_in)) return 0;
        required[e/64] |= UINT64_C(1) << (e%64);
    }
    return 1;
}

int check(int w, int b, int nrows, int q, const int *rr,
          const Word *uu, const Word *pool, Word *required) {
    width = w; blocks = b; nr = nrows; quota = q;
    rows = rr; up = uu; nodes = 0;
    int active[nr];
    for (int r = 0; r < nr; ++r) active[r] = r;
    return visit(pool, required, active, nr) ? nodes : -nodes;
}
