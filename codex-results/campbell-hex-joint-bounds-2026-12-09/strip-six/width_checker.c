#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
typedef uint64_t U;
typedef struct { U cells; int size; } Target;
typedef struct { U b, r; int k, red, value; } Entry;

enum { MAX = 960, CACHE = 1 << 22 };
static int w, n, count;
static U adj[60];
static Target paths[MAX];
static Entry memo[CACHE];

static U bit(int i) { return UINT64_C(1) << i; }
static U low(U x) { return x & (0-x); }
static int index_of(U x) { return __builtin_ctzll(x); }
static int size(U x) { return __builtin_popcountll(x); }

static void routes(int last, U cells, int len) {
    int row = last / w;
    if (row == 5) {
        if (count == MAX) abort();
        paths[count++] = (Target){cells, len};
        return;
    }
    if (len + 5 - row > 7) return;
    for (U x = adj[last] & ~cells; x; x &= x-1) {
        int i = index_of(x);
        if (i >= w && !(adj[i] & (cells ^ bit(last))))
            routes(i, cells | bit(i), len+1);
    }
}

static int wins(U b, U r, int k, int red, Target *p, int m) {
    if (!m) return 0;
    U hash = b*UINT64_C(0x9e3779b97f4a7c15) ^
             r*UINT64_C(0xbf58476d1ce4e5b9) ^
             (U)(2*k+red)*UINT64_C(0x94d049bb133111eb);
    Entry *e = &memo[(hash ^ (hash >> 32)) & (CACHE-1)];
    if (e->value && e->b == b && e->r == r && e->k == k && e->red == red)
        return e->value-1;

    U single = 0;
    for (int i = 0; i < m; ++i) {
        if (p[i].size == 0) return 1;
        if (p[i].size == 1) single |= p[i].cells;
    }
    if (single && (!red || (single & (single-1)))) return 1;
    if (k <= 1) return 0;
    if (!red && k == 2) {
        U mate[60] = {0};
        for (int i = 0; i < m; ++i) {
            U x = low(p[i].cells), y = p[i].cells ^ x;
            int a = index_of(x), c = index_of(y);
            if ((mate[a] && mate[a] != y) || (mate[c] && mate[c] != x))
                return 1;
            mate[a] = y;
            mate[c] = x;
        }
        return 0;
    }

    int score[60] = {0};
    U moves = single;
    if (!single) {
        for (int i = 0; i < m; ++i) {
            moves |= p[i].cells;
            for (U s = p[i].cells; s; s &= s-1)
                score[index_of(s)] += 1 << (2*(7-p[i].size));
        }
    }
    int value = red;
    Target q[MAX];
    while (moves) {
        int j = index_of(moves);
        for (U s = moves & (moves-1); s; s &= s-1) {
            int i = index_of(s);
            if (score[i] > score[j]) j = i;
        }
        U x = bit(j);
        moves ^= x;
        int t = 0;
        for (int i = 0; i < m; ++i) {
            Target a = p[i];
            if (a.cells & x) {
                if (!red) q[t++] = (Target){a.cells ^ x, a.size-1};
            } else if (red || a.size < k) {
                q[t++] = a;
            }
        }
        if (wins(b | (red ? 0 : x), r | (red ? x : 0),
                 k-!red, !red, q, t) != red) {
            value = !red;
            break;
        }
    }
    *e = (Entry){b, r, k, red, value+1};
    return value;
}

static int test(U b, U r, int k, int red) {
    Target t[MAX];
    int m = 0;
    for (int i = 0; i < count; ++i) {
        if (paths[i].cells & r) continue;
        U cells = paths[i].cells & ~b;
        int len = size(cells);
        if (len <= k) t[m++] = (Target){cells, len};
    }
    return wins(b, r, k, red, t, m);
}

static void board(int width) {
    w=width; n=6*w; count=0;
    for (int i=0; i<n; ++i) adj[i]=0;
    const int dr[]={0,0,1,1,-1,-1}, dc[]={1,-1,0,-1,0,1};
    for (int i=0; i<n; ++i)
        for (int j=0; j<6; ++j) {
            int r=i/w+dr[j], c=i%w+dc[j];
            if (0<=r && r<6 && 0<=c && c<w) adj[i]|=bit(r*w+c);
        }
    for (int c=0; c<w; ++c) routes(c,bit(c),1);
    for (int i=0; i<CACHE; ++i) memo[i].value=0;
}
static U cell(char col, char row) { return bit((row-'1')*w+(col-'a')); }
static void require(int good) {
    if (!good) { fputs("certificate failed\n",stderr); exit(1); }
}
const char *exceptions[]={
 "f1 e1","e1 f1","c1 d3","c2 d3","d2 d3","c3 d3","f2 d3","f3 d3","e5 d3","e6 d3",
 "d3 e4","c4 e4","d4 e4","e3 b5","d5 b5","e4 d4","f4 d4","f5 d4","f6 d4",
 "c6 d6","d6 c5","b6 d5"
};
static U named(const char *s,int offset){return cell(s[0]+offset,s[1]);}
void upper(int row) {
    board(10); require(count==690);
    U b=named("e2",1);
    for(int x=0;x<w;x++){
        U r=bit(row*w+x); if(r==b) continue;
        U a=named("e3",1);
        for(unsigned i=0;i<sizeof(exceptions)/sizeof(*exceptions);i++)
            if(r==named(exceptions[i],1)) a=named(exceptions[i]+3,1);
        require(!(a&(b|r)) && test(b|a,r,7,1));
    }
    require(test(b|named("e3",1),0,7,1));
    printf("upper row %d passed\n",row+1);
}
static const char *red9[] = {
    "b5 b5 c2 d2 e2 f2 f2 g2 h2",
    "b5 b5 c3 d3 b6 e3 f3 h1 i1",
    "b5 b4 c4 d4 d4 d6 f4 h2 h2"
};
void lower(int first, int last) {
    board(9); require(count==594);
    for (int i=first; i<=last; ++i) {
        const char *s=red9[i/9]+3*(i%9);
        U b=bit(i), r=named(s,0);
        require(b!=r);
        int checked=0;
        for(int j=0;j<n;j++) {
            U x=bit(j);
            if(x&(b|r)) continue;
            require(!test(b|x,r,7,1));
            ++checked;
        }
        require(checked==52);
        printf("%c%d held by %c%c\n",'a'+i%9,1+i/9,s[0],s[1]);
    }
}

int main(int argc,char **argv) {
    if(argc==2) {
        int id=atoi(argv[1]);
        if(id<0) upper(-id-1);
        else lower(id,id);
    } else {
        for(int y=0;y<6;y++) upper(y);
        lower(0,26);
    }
}
