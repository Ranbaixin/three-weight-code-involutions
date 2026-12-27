// Independent finite check using only the two binary monomial maps and
// the basis images of the standard edge.  No Lean table is read.
// Build with c++ -O2 -std=c++20.  The executable never needs a network.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <map>
#include <set>
#include <cstdlib>
#include <unordered_map>
#include <vector>
using namespace std;

#define require(b) do { if (!(b)) { cerr<<"failed at "<<__LINE__<<": "<<#b<<"\n"; exit(1); } } while(false)
using Lin = array<int,5>;
using Form = array<int,5>;
constexpr Lin id{1,2,4,8,16}, M{1,29,22,17,25};
constexpr int N = 64512;
int mul[32][32], squareOf[32], recip[32];

void field() {
    for (int i=0;i<32;++i) for (int j=0;j<32;++j) {
        int q=i;
        for (int m=j;m;m>>=1) {
            if (m&1) mul[i][j]^=q;
            q=(q<<1)^((q&16) ? 37 : 0);
        }
        if (i==j) squareOf[i]=mul[i][j];
        if (mul[i][j]==1) recip[i]=j;
    }
    for (int i=1;i<32;++i) require(recip[i]!=0);
}
int act(const Lin& p, int x) {
    int s=0;
    while (x) { s^=p[countr_zero(unsigned(x))]; x&=x-1; }
    return s;
}
Lin product(const Lin& p, Lin q) {
    for (int& x:q) x=act(p,x);
    return q;
}
Lin scaled(int k, Lin a) {
    for (int& x:a) x=mul[k][x];
    return a;
}
Lin inv(const Lin& p) {
    Lin r{};
    for (int j=1;j<32;++j) {
        int x=act(p,j);
        if (has_single_bit(unsigned(x))) r[countr_zero(unsigned(x))]=j;
    }
    require(product(p,r)==id);
    return r;
}
int key(Lin a) {
    int y=0;
    for (int x:a) y=32*y+x;
    return y;
}
// Normalize by the first frame vector, then use the orbit of the second.
// All nontrivial elements have Frobenius orbit of size five.
Lin norm(Lin a) {
    a=scaled(recip[a[0]],a);
    Lin best=a;
    for (int i=1;i<5;++i) {
        for (int& x:a) x=squareOf[x];
        if (a[1]<best[1]) best=a;
    }
    return best;
}
vector<Lin> frames;
unordered_map<int,int> names;
void enumerate(Lin a,int k,unsigned span) {
    if (k==5) {
        require(names.emplace(key(a),int(frames.size())).second);
        frames.push_back(a);
        return;
    }
    for (int t=1;t<32;++t) if (!(span>>t&1)) {
        a[k]=t;
        if (k==1 && norm(a)[1]!=t) continue;
        unsigned bigger=span;
        for (int u=0;u<32;++u) if (span>>u&1) bigger|=1u<<(t^u);
        enumerate(a,k+1,bigger);
    }
}
int at(const Lin& a) { return names.at(key(norm(a))); }
// Modulo the affine functions, each row of x^(1+2^b) is determined
// by its ten polar values on distinct pairs from the basis.
Form forms(int side,const Lin& a) {
    Form f{};
    for (int i=0;i<5;++i) for (int j=i+1;j<5;++j) {
        int x=a[i],y=a[j],u=squareOf[x],v=squareOf[y];
        if (side) { u=squareOf[u]; v=squareOf[v]; }
        int b=mul[u][y]^mul[x][v];
        for (int k=0;k<5;++k) f[k]=2*f[k]+((b>>k)&1);
    }
    return f;
}
int meet(Form p, Form q) {
    array<int,10> piv{};
    int r=0;
    for (Form f:{p,q}) for (int x:f) while (x) {
        int i=countr_zero(unsigned(x));
        if (!piv[i]) { piv[i]=x; ++r; break; }
        x^=piv[i];
    }
    return 22-6-r;
}
using Star=array<int,31>;
vector<Star> g(2*N);
bool linked(int u,int v) { return binary_search(g[u].begin(),g[u].end(),v); }
void build() {
    for (int s:{0,1}) {
        set<int> opposite;
        int equal=0;
        for (int i=0;i<N;++i) {
            int r=meet(forms(s,id),forms(1-s,frames[i]));
            require(r<11);
            if (r==10) opposite.insert(i);
            int l=meet(forms(s,id),forms(s,frames[i]));
            equal+=(l==11);
            require(l!=10);
        }
        require(opposite.size()==31 && equal==1);
        set<int> step;
        for (int j=1;j<=31;++j) step.insert(at(product(s?inv(M):M,scaled(j,id))));
        require(step==opposite);
        for (int i=0;i<N;++i) {
            auto& a=g[i+s*N];
            int t=0;
            for (int k:opposite) a[t++]=(1-s)*N+at(product(frames[k],frames[i]));
            sort(a.begin(),a.end());
            require(adjacent_find(a.begin(),a.end())==a.end());
        }
    }
    for (int u=0;u<2*N;++u) for (int v:g[u]) require(linked(v,u));
}
int common(int u,int v) {
    int c=0;
    for (int x:g[u]) c+=linked(v,x);
    return c;
}
vector<int> bfs(int root) {
    vector<int> d(2*N,-1),q{root};
    d[root]=0;
    for (size_t i=0;i<q.size();++i) {
        int x=q[i];
        for (int y:g[x]) if (d[y]<0) { d[y]=d[x]+1; q.push_back(y); }
    }
    require(q.size()==2*N);
    return d;
}
void layers(int side) {
    int origin=side*N+at(id);
    auto d=bfs(origin);
    array<int,8> totals{};
    map<int,int> overlaps;
    map<pair<int,int>,int> spectrum;
    for (int v=0;v<2*N;++v) {
        require(d[v]>=0 && d[v]<8);
        totals.at(d[v])++;
        if (d[v]==2) overlaps[common(origin,v)]++;
        spectrum[{d[v],meet(forms(side,id),forms(v/N,frames[v%N]))}]++;
    }
    require((totals==array<int,8>{1,31,620,8215,46221,56265,17670,1}));
    require((overlaps==map<int,int>{{1,310},{2,310}}));
    require(d[(1-side)*N+at(id)]==7);
    auto opposite=bfs((1-side)*N+at(id));
    for (int x:g[origin]) {
        require(opposite[(1-x/N)*N+x%N]==5);
        require(meet(forms(1-side,id),forms(side,frames[x%N]))==7);
    }
    cout<<"exponent "<<(side?5:3)<<", (distance, dimension, count)\n";
    for (auto [p,n]:spectrum) cout<<p.first<<" "<<p.second<<" "<<n<<"\n";
    cout<<"common neighbours at distance 2: one 310, two 310\n";
}
void local_action() {
    // Rebuild both stars from the field, then read the squares from g.
    Star l{},r{};
    set<int> S;
    int a=1;
    for (int i=0;i<31;++i) {
        l[i]=N+at(product(M,scaled(a,id)));
        r[i]=at(product(inv(M),scaled(a,M)));
        a=mul[2][a];
    }
    for (int x=1;x<=16;x*=2) { S.insert(x); S.insert(31-x); }
    set<pair<int,int>> pairs;
    for (int i=0;i<31;++i) for (int j=0;j<31;++j) {
        if (i!=j) {
            int c=S.count((j-i+31)%31)?1:2;
            require(common(l[i],l[j])==c && common(r[i],r[j])==c);
        }
        if (i && j && linked(r[i],l[j])) pairs.insert({i,j});
    }
    require(pairs.size()==20);
    cout<<"squares (right, left)";
    for (auto [i,j]:pairs) cout<<" ("<<i<<","<<j<<")";
    cout<<"\n";
    Star c{}; c[0]=3; c[1]=1;
    for (int expected : {6,18,30,31}) {
        Star z{};
        for (int i=0;i<31;++i) {
            long v=17*c[i];
            for (int x:S) { long u=c[(i+x)%31]; v+=u*u; }
            z[i]=int(v%4093);
        }
        require(int(set<int>(z.begin(),z.end()).size())==expected);
        c=z;
    }
    int fixes=0;
    for (int x:S) for (int y:S) {
        bool ok=true;
        for (auto [i,j]:pairs) ok=ok && pairs.count({(i*x)%31,(j*y)%31});
        if (ok) {
            require(x==y && has_single_bit(unsigned(x)));
            ++fixes;
        }
    }
    require(fixes==5);
    cout<<"compatible pairs "<<fixes<<", flag count "<<2*N*31
        <<", product "<<2*N*31*fixes<<"\n";
}
int main() {
    field();
    enumerate(id,1,3);
    require(frames.size()==N);
    build();
    layers(0); layers(1);
    local_action();
}
