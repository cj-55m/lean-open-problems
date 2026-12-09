#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <iterator>
#include <map>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using P = pair<int,int>;
using Path = vector<P>;
using U = __uint128_t;

constexpr int MaxTargets = 2048, Slots = 1 << 19;
const P steps[] = {{1,0},{-1,0},{0,1},{-1,1},{0,-1},{1,-1}};
struct Entry { U blue, red; int epoch, k; bool turn, value; };
static Entry memo[Slots];
static int epoch;

int pop(U x) {
    return __builtin_popcountll(uint64_t(x)) +
           __builtin_popcountll(uint64_t(x >> 64));
}
int index_of(U x) {
    return uint64_t(x) ? __builtin_ctzll(uint64_t(x))
                       : 64 + __builtin_ctzll(uint64_t(x >> 64));
}
U bit(int i) { assert(0 <= i && i < 128); return U(1) << i; }
bool has(const Path& p, P v) { return find(p.begin(), p.end(), v) != p.end(); }
bool adjacent(P u, P v) {
    return find(begin(steps), end(steps),
                P{u.first-v.first,u.second-v.second}) != end(steps);
}

void walk(Path& p, int cap, vector<Path>& out) {
    auto [x,y] = p.back();
    if (y == 5) { out.push_back(p); return; }
    if (int(p.size()) + 5 - y > cap) return;
    for (auto [dx,dy] : steps) {
        P v{x+dx,y+dy};
        if (v.second < 1 || v.second > 5 || has(p,v)) continue;
        if (any_of(p.begin(), p.end()-1, [&](P u){return adjacent(u,v);}))
            continue;
        p.push_back(v);
        walk(p,cap,out);
        p.pop_back();
    }
}
vector<Path> shapes(int cap) {
    Path p{{0,0}};
    vector<Path> out;
    walk(p,cap,out);
    return out;
}
Path shift(Path p, int d) {
    for (auto& v : p) v.first += d;
    return p;
}
vector<Path> window(const vector<Path>& s, int width) {
    vector<Path> out;
    for (const auto& p : s) for (int x=0; x<width; ++x) {
        auto q = shift(p,x);
        if (all_of(q.begin(),q.end(),[&](P v){
                return 0 <= v.first && v.first < width;
            })) out.push_back(q);
    }
    return out;
}

bool win(const U* f, int n, int k, bool red, U b=0, U r=0) {
    if (!n) return false;
    U h = b*0xd6e8feb86659fd93ULL + r*0xa0761d6478bd642fULL + 2*k + red;
    auto& e = memo[(h ^ (h>>24) ^ (h>>43)) & (Slots-1)];
    if (e.epoch==epoch && e.blue==b && e.red==r && e.k==k && e.turn==red)
        return e.value;

    U single=0, cells=0;
    for (int i=0; i<n; ++i) {
        if (!f[i]) return true;
        if (!(f[i] & (f[i]-1))) single |= f[i];
        cells |= f[i];
    }
    if (single && (!red || pop(single)>1)) return true;
    if (k<=1) return false;

    // With two placements and no singleton, a fork requires two
    // distinct two-cell targets sharing the first Blue claim.
    if (k==2 && !red) {
        U mate[128]{};
        for (int i=0; i<n; ++i) {
            U x=f[i]&-f[i], y=f[i]^x;
            int u=index_of(x), v=index_of(y);
            if ((mate[u] && mate[u]!=y) || (mate[v] && mate[v]!=x))
                return true;
            mate[u]=y;
            mate[v]=x;
        }
        return false;
    }

    unsigned score[128]{};
    if (!single) for (int i=0; i<n; ++i)
        for (U s=f[i]; s; s&=s-1) score[index_of(s)] += 1u << (2*(8-pop(f[i])));

    U next[MaxTargets];
    bool value=red;
    // A unique singleton on Red's turn forces that reply.
    for (U moves=single ? single : cells; moves;) {
        int j=index_of(moves);
        for (U s=moves; s; s&=s-1)
            if (score[index_of(s)] > score[j]) j=index_of(s);
        U x=bit(j);
        moves^=x;
        int m=0;
        for (int i=0; i<n; ++i) {
            if (red) {
                if (!(f[i]&x)) next[m++]=f[i];
            } else {
                U d=f[i]&~x;
                if (pop(d)<k) next[m++]=d;
            }
        }
        if (win(next,m,k-!red,!red,b|(red?0:x),r|(red?x:0)) != red) {
            value=!red;
            break;
        }
    }
    e={b,r,epoch,k,red,value};
    return value;
}

bool test(const vector<Path>& paths, const Path& b, const Path& r,
          int k, bool red) {
    U f[MaxTargets];
    int n=0;
    map<P,int> labels;
    for (const auto& p : paths) {
        if (any_of(p.begin(),p.end(),[&](P v){return has(r,v);})) continue;
        Path d;
        for (P v : p) if (!has(b,v)) d.push_back(v);
        if (int(d.size())>k) continue;
        U mask=0;
        for (P v : d)
            mask |= bit(labels.emplace(v,int(labels.size())).first->second);
        assert(n<MaxTargets);
        f[n++]=mask;
    }
    sort(f,f+n);
    n=unique(f,f+n)-f;
    ++epoch;
    return win(f,n,k,red);
}
P cell(const string& s, int i=0) { return {s.at(i)-'a',s.at(i+1)-'1'}; }
int t(P p) { return 2*p.first+p.second; }

void upper7() {
    auto p=window(shapes(7),9);
    assert(p.size()==594);
    const string book[]={
        "e1 e3 e3 e3", "d3 e3 e3 e3", "b5 d3 e3 e3 e3",
        "e4 d4 d4 e3 e3 e3", "b5 d3 d4 e3 e3 e3", "d6 c5 d3 d4 e3 e3 e3"
    };
    P a=cell("e2");
    int count=0;
    for (int y=0; y<6; ++y) {
        int i=0;
        for (int x=0; x<9; ++x) {
            P r{x,y};
            if (r==a || t(r)<9) continue;
            P b=cell(book[y],i);
            i+=3;
            assert(b!=a && b!=r && test(p,{a,b},{r},7,true));
            ++count;
        }
    }
    assert(count==32 && test(p,{a,cell("e3")},{},7,true));
    cout << "Cap seven by nine passed\n";
}

void defense7() {
    vector<Path> through[6];
    for (const auto& p : shapes(7))
        for (auto [x,y] : p) through[y].push_back(shift(p,-x));
    // Here D denotes column zero and the digit is the zero-based row.
    const string early[]={
        "A5 A5 C4 B5 B5 C0 C4 C4 C5 D1 C0 D2 D3 E2 D5 C0 C0 E2 E3 E4 E5 C0",
        "D0 B5 C4 C4 C5 C5 D0 C1 D2 D3 E2 D5 C1 D0 E2 E3 E4 E5 C1",
        "B5 C5 C5 D1 D1 D3 D3 D5 D5 C2 D1 E2 E3 F2 E5 C2"
    };
    for (int j=0; j<3; ++j) {
        P a{0,j}, r{-1,j+2};
        int i=0, second=0, third=0;
        for (int x=-2; x<=14; ++x) for (int y=0; y<6; ++y) {
            P b{x,y};
            if (t(b)<j || t(b)>j+26 || b==a || b==r) continue;
            P q;
            if (x<=2) {
                q={early[j].at(i)-'D',early[j].at(i+1)-'0'};
                i+=3;
            } else q=(y==0 || y==5) ? P{-1,j} : P{x-1,y+1};
            assert(q!=a && q!=b && q!=r && 0<=q.second && q.second<6);
            assert(min(abs(t(q)-j),abs(t(q)-t(b)))<=2);
            for (int v=0; v<6; ++v) {
                int far=(t(b)+14-v)/2;
                for (int u=-9; u<=far; ++u) {
                    P c{u,v};
                    if (c==a || c==b || c==r || c==q) continue;
                    if (u!=far && min(abs(t(c)-j),abs(t(c)-t(b)))>12) continue;
                    vector<Path> p;
                    for (auto [col,row] : {a,b,c})
                        for (const auto& w : through[row]) p.push_back(shift(w,col));
                    assert(!test(p,{a,b,c},{r,q},5,true));
                    ++third;
                }
            }
            ++second;
        }
        assert(i==int(early[j].size())+1 && second==79 && third==9233);
        cout << "Defense row " << j+1 << " passed: " << second << ' ' << third << '\n';
    }
}

void cap8() {
    auto s=shapes(8);
    auto p=window(s,8);
    assert(p.size()==966);
    const string blue[]={
        "f1 f1 f1 f1 f1 d2 f1 f1", "f1 f1 f1 f1 f2 e2 f1 f1",
        "f1 f1 f1 f1 -- d2 f1 f1", "f1 f1 f2 e4 d4 d2 d2 f1",
        "f1 e2 d2 c5 d2 d2 d2 f1", "d2 e4 d4 d2 d2 d2 d2 f1"
    };
    P a=cell("e3");
    for (int y=0; y<6; ++y) for (int x=0; x<8; ++x) {
        P r{x,y};
        if (r==a) continue;
        P b=cell(blue[y],3*x);
        assert(b!=a && b!=r && test(p,{a,b},{r},6,true));
    }
    assert(test(p,{a,cell("f1")},{},6,true));

    p=window(s,7);
    assert(p.size()==758);
    const string red[]={
        "b1 a3 b3 c3 d3 e3 f3", "a1 a4 c1 d1 d4 f1 f4", "a1 b1 b5 f1 d5 e5 f5"
    };
    for (int y=0; y<3; ++y) for (int x=0; x<7; ++x) {
        P b{x,y}, r=cell(red[y],3*x);
        assert(b!=r && !test(p,{b},{r},7,false));
    }
    cout << "Cap eight by eight and minimum width passed\n";
}

int main(int argc,char** argv) {
    assert(shapes(6).size()==32 && shapes(7).size()==96 && shapes(8).size()==208);
    string mode=argc==1 ? "all" : argv[1];
    assert(mode=="all" || mode=="7" || mode=="8" || mode=="red");
    if (mode=="all" || mode=="7") upper7();
    if (mode=="all" || mode=="red") defense7();
    if (mode=="all" || mode=="8") cap8();
}
