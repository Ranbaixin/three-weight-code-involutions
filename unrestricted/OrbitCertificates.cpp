// Joint Walsh certificates. The first four layers follow the prefix
// enumeration in inverse.cpp, dropping the extra pair budgets.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <map>
#include <vector>

#include <limits>
#include <stdexcept>
using namespace std;
static_assert(numeric_limits<int>::digits >= 31 && numeric_limits<unsigned>::digits >= 32);
void add_count(uint64_t& count, uint64_t delta = 1) {
    if (delta > numeric_limits<uint64_t>::max() - count)
        throw overflow_error("counter overflow");
    count += delta;
}
using Mask = uint64_t;
using Tail = array<int,4>;
using Options = vector<Tail>;
using Domain = array<Options,64>;

int character[64][64], f[512], h[64], budget[512];
map<array<int,4>, Options> table[64];
void require(bool ok) {
    if (!ok) throw runtime_error("joint certificate failure");
}
int sign(int v) { return 1-2*(popcount(unsigned(v)) & 1); }
Mask bit(int i) { return Mask(1) << i; }

void prepare() {
    // The six-bit slice agrees with NormalForm.model.
    for (int x = 0; x < 64; ++x) {
        for (int i = 0; i < 64; ++i) character[x][i] = sign(x & i);
        for (int j = 0; j < 3; ++j) if (!(x & (3 << (2*j)))) h[x] |= 1 << j;
        int base = (0xeee1ebe4eed21428ULL >> x & 1) ? -1 : 1;
        vector<int> support;
        for (int t = 0; t < 8; ++t) {
            int v = base*sign(h[x] & t);
            f[x+64*t] = v;
            if (v < 0) support.push_back(t);
        }
        if (x == 0) continue;
        for (unsigned b = 0; b < (1u << support.size()); ++b) {
            int a[8]{};
            for (unsigned i = 0; i < support.size(); ++i)
                for (int y = 0; y < 8; ++y)
                    a[y] += sign(y & support[i])*sign(b & (1u << i));
            table[x][{a[0],a[1],a[2],a[4]}].push_back({a[3],a[5],a[6],a[7]});
        }
    }
    array<int,5> histogram{};
    for (int j = 0; j < 512; ++j) {
        int w = 0;
        for (int x = 0; x < 512; ++x) w += f[x]*sign(x & j);
        if (!j) { require(w == -184); continue; }
        require((72-w)%32 == 0 && 0 <= (72-w)/32 && (72-w)/32 <= 4);
        budget[j] = (72-w)/32;
        ++histogram[budget[j]];
    }
    require(histogram == array<int,5>{6,45,303,151,6});
}

struct Layer {
    Mask points = 0;
    array<int8_t,64> a{}, pairs{};
    void insert(int i) {
        for (Mask t = points; t; t &= t-1) ++pairs[i^countr_zero(t)];
        points |= bit(i);
    }
    bool valid() {
        for (int x = 0; x < 64; ++x) {
            int v = 0;
            for (Mask t = points; t; t &= t-1) v += character[x][countr_zero(t)];
            if (x && ((h[x] && abs(v)>4) || (!h[x] && f[x]>0 && v))) return false;
            a[x] = v;
        }
        return true;
    }
};

bool compatible(const Layer& u, const Layer& v, int d) {
    for (int x = 1; x < 64; ++x) {
        if (h[x] == d && u.a[x] != -f[x]*v.a[x]) return false;
        // Energy is 32 on a plane and at most 64 elsewhere.
        if (h[x] && h[x] != d && abs(u.a[x]) == 4 && abs(v.a[x]) == 4) return false;
        if (!h[x] && abs(u.a[x]) >= 6 && abs(v.a[x]) >= 6) return false;
    }
    return true;
}

vector<Layer> first[64], others[64];
void generate(int left, int start, int checksum, Layer layer, bool anchor) {
    if (!left) {
        if (!anchor && first[checksum].empty()) return;
        if (layer.valid()) (anchor ? first : others)[checksum].push_back(layer);
        return;
    }
    for (int i = start; i <= 64-left; ++i) {
        if (anchor && !start && i) break;
        if (left == 1 && !anchor && first[checksum^i].empty()) continue;
        Layer a = layer;
        a.insert(i);
        if (a.pairs[1] || a.pairs[2] || a.pairs[4] || a.pairs[8] ||
            a.pairs[16] || a.pairs[32]) continue;
        generate(left-1,i+1,checksum^i,a,anchor);
    }
}


// Each mask d of weight <=2 specifies a face x such that (x&d)==d.
// Four blocks of 22 bits describe a sum of face tests on the missing layers.
using Bits = __uint128_t;
unsigned keys[64];
int n0;
uint64_t starts, splits, leaves;
int maxDepth;
int low(Bits v) {
    return uint64_t(v) ? countr_zero(uint64_t(v)) : 64+countr_zero(uint64_t(v>>64));
}
int parity(Bits v) { return popcount(uint64_t(v) ^ uint64_t(v>>64)) & 1; }

// Check the dual witness by summing the original entries. No division,
// row-span calculation, linear solve, rank or choice of representatives.
bool valid(Bits w, const Domain& rows) {
    int total = 0;
    for (int z=0;z<64;z++) {
        int residue=-1;
        int weights[4];
        for (int j=0;j<4;j++) weights[j]=popcount(unsigned(w>>(22*j)) & keys[z]);
        for (const Tail& row: rows[z]) {
            int val=0;
            for (int j=0;j<4;j++) val+=weights[j]*row[j];
            int mod=(val%16+16)%16;
            if (residue>=0 && mod!=residue) return false;
            residue=mod;
        }
        if (residue<0) return false;
        total+=residue;
    }
    return total%16!=0;
}

ofstream output;
bool negativeTest;
void prove(Domain& rows, int depth) {
    maxDepth=max(maxDepth,depth);
    Bits piv[88]{};
    auto reduce=[&](Bits v) {
        while (v && piv[low(v)]) v^=piv[low(v)];
        return v;
    };
    int sums[4][22]{};
    int branch=-1, best=0;
    for (int z=0;z<64;z++) {
        const auto& vals=rows[z];
        require(!vals.empty());
        const Tail& base=vals.front();
        unsigned co=keys[z];
        for (int p=0;p<22;p++) if (co>>p&1)
            for (int j=0;j<4;j++) sums[j][p]+=base[j];
        unsigned masks=0;
        for (auto tail:vals) {
            Bits v=0;
            int key=0;
            for (int j=0;j<4;j++) {
                int delta=tail[j]-base[j];
                require(delta%8==0);
                if (delta%16) {key|=1<<j; v|=Bits(co)<<(22*j);}
            }
            masks|=1u<<key;
            v=reduce(v);
            if (v) piv[low(v)]=v;
        }
        // Prefer a non-affine row. Splitting only on exact values is enough.
        int score=popcount(masks);
        if (score>1 && (score&(score-1))) score+=16;
        if (score>1 && score>best) {branch=z;best=score;}
    }
    Bits rhs=0;
    for (int j=0;j<4;j++) for (int p=0;p<22;p++) {
        require(sums[j][p]%8==0);
        if (sums[j][p]%16) rhs|=Bits(1)<<(j*22+p);
    }
    Bits diff=reduce(rhs);
    if (diff) {
        int top=low(diff);
        Bits w=Bits(1)<<top;
        for (int i=top-1;i>=0;--i) if (parity(piv[i]&w)) w|=Bits(1)<<i;
        require(valid(w,rows));
        if (!negativeTest) {require(!valid(0,rows));negativeTest=true;}
        output << '[';
        for(int j=0;j<4;j++) output << (j ? "," : "") << (unsigned(w>>(22*j)) & ((1u<<22)-1));
        output << ']';
        add_count(leaves);
        return;
    }
    require(branch>=0);
    add_count(splits);
    Options orig=rows[branch];
    output << "[" << branch << ",[";
    sort(orig.begin(),orig.end());
    for (auto t:orig) {
        if(t!=orig.front())output<<',';
        rows[branch]={t};
        prove(rows,depth+1);
    }
    output<<"]]";
    rows[branch]=orig;
}

// Action on anchored sets of first four layers. Independent shifts are
// allowed only in the two-bit block indexed by the singleton tag.
using Key=array<Mask,4>;
uint64_t all, canonical[4];
struct Sym {
    int to[3], x[64];
};
vector<Sym> group;
void make_group() {
    int perm[]={0,1,2};
    do {
        for (int exchange:{0,1}) {
            Sym g{};
            copy_n(perm,3,g.to);
            for(int n=0;n<64;n++) for(int i=0;i<3;i++)
                for(int j=0;j<2;j++) g.x[n]|=((n>>(2*i+j))&1)<<(2*perm[i]+(j^exchange));
            for (int n=0;n<512;++n) {
                int y=g.x[n%64];
                for(int i=0;i<3;i++) y|=((n>>(6+i))&1)<<(6+perm[i]);
                require(f[n]==f[y]);
            }
            group.push_back(g);
        }
    } while(next_permutation(perm,perm+3));
}
Mask transform(Mask s,int move,const Sym& g) {
    Mask r=0;
    for (;s;s&=s-1) r|=bit(g.x[countr_zero(s)^move]);
    return r;
}

bool chosen(const Key& key) {
    add_count(all);
    for (int i=0;i<3;i++) for (int j=1;j<4;j++)
        if(transform(key[i+1],j<<(2*i),group[0])<key[i+1])return false;
    add_count(canonical[0]);
    for(int k=0;k<12;k++) {
        const auto& g=group[k];
        for(Mask w=key[0];w;w&=w-1) {
            int move=countr_zero(w);
            Key cand{};
            cand[0]=transform(key[0],move,g);
            if(cand[0]>key[0]) continue;
            if(cand[0]<key[0]) return false;
            for(int i=0;i<3;i++) {
                Mask best=~Mask(0);
                for(int j=0;j<4;j++) best=min(best,transform(key[i+1],move^(j<<(2*i)),g));
                cand[1+g.to[i]]=best;
            }
            if(cand<key)return false;
        }
        if(k==0)add_count(canonical[1]);
    }
    add_count(canonical[2]);
    return true;
}
void search(const Layer& z, const vector<Layer>& pool) {
    vector<const Layer*> choices[5];
    for (int i : {1,2,4}) for (const auto& u : pool)
        if (compatible(u,z,i)) choices[i].push_back(&u);
    for (auto a : choices[1]) for (auto b : choices[2]) {
        if (!compatible(*a,*b,3)) continue;
        for (auto c : choices[4]) {
            if (!compatible(*a,*c,5) || !compatible(*b,*c,6)) continue;
            bool ok = true;
            Domain options;
            for (int x = 1; x < 64; ++x) {
                auto it = table[x].find({z.a[x],a->a[x],b->a[x],c->a[x]});
                if (it == table[x].end()) { ok = false; break; }
                options[x] = it->second;
            }
            if (ok && chosen({z.points,a->points,b->points,c->points})) {
                options[0]={n0==2 ? Tail{6,6,6,10} : Tail{8,8,8,8}};
                add_count(starts);
                output<<"[["<<z.points<<","<<a->points<<","<<b->points<<","<<c->points<<"],";
                prove(options,0);
                output<<"]\n";
            }
        }
    }
}

int main() {
    output.open("joint.jsonl");
    require(bool(output));
    prepare();make_group();
    for(int x=0;x<64;x++) {
      int i=0;
      for(int m=0;m<64;m++)if(popcount(unsigned(m))<=2) {
        if((x&m)==m) keys[x]|=1<<i;
        i++;
      }
    }
    for (int size : {2,4}) {
        n0 = size; all=0;fill_n(canonical,4,0);
        starts=splits=leaves=0; maxDepth=0; negativeTest=false;
        for (auto& bucket : first) bucket.clear();
        for (auto& bucket : others) bucket.clear();
        generate(n0,0,0,{},true);
        generate(n0 == 2 ? 6 : 4,0,0,{},false);
        for (int i = 0; i < 64; ++i)
            for (const auto& z : first[i]) search(z,others[i]);

        cout<<"anchored "<<all<<" shear "<<canonical[0]<<" shift "<<canonical[1]<<" blocks "<<canonical[2]<<endl;
        output.flush();
        require(bool(output));
        require(starts==(size==2 ? 198u : 105u));
        require(negativeTest && all==(size==2 ? 290304u : 274176u));
        cout << "size " << size << " prefixes " << starts << " splits " << splits
             << " leaves " << leaves << " depth " << maxDepth << " rejected zero witness" << endl;
    }
}
