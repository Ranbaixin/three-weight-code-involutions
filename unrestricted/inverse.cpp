// A second exclusion. Recover the missing layers from their Fourier values
// using 22 parity checks and exact integer inversion. No subset index.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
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
using Row = array<int,64>;
using Tail = array<int,2>;
using Options = vector<Tail>;
using Domain = array<Options,64>;

int character[64][64], f[512], h[64], budget[512];
map<array<int,4>, Options> table[64];
void require(bool ok) {
    if (!ok) throw runtime_error("inverse search consistency check");
}
int sign(int v) { return 1-2*(popcount(unsigned(v)) & 1); }
Mask bit(int i) { return Mask(1) << i; }

void prepare() {
    // Use the original six-bit truth table, before the final shear.
    for (int x = 0; x < 64; ++x) {
        for (int i = 0; i < 64; ++i) character[x][i] = sign(x & i);
        for (int j = 0; j < 3; ++j) if (!(x & (3 << (2*j)))) h[x] |= 1 << j;
        int base = (0xefe0fbf4efd33804ULL >> x & 1) ? -1 : 1;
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
            table[x][{a[0],a[1],a[2],a[4]}].push_back({a[3],a[5]});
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
        for (int j = 1; j < 64; ++j) if (pairs[j] > budget[j]) return false;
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
    int counts[64]{};
    for (Mask a = u.points; a; a &= a-1)
        for (Mask b = v.points; b; b &= b-1) {
            int i = countr_zero(a)^countr_zero(b);
            if (++counts[i] > budget[64*d+i]) return false;
        }
    return true;
}

vector<Layer> first[64], others[64];
void generate(int left, int start, int checksum, Layer layer, bool anchor) {
    if (!left) {
        if (anchor) {
            // Select the least bit mask among the translates containing zero.
            for (Mask a = layer.points; a; a &= a-1) {
                Mask r = 0;
                for (Mask b = layer.points; b; b &= b-1)
                    r |= bit(countr_zero(a)^countr_zero(b));
                if (r < layer.points) return;
            }
        } else if (first[checksum].empty()) return;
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

// Columns for the constant, six linear and fifteen square-free quadratic
// monomials. A dependent column gives a kernel vector with a fresh high bit.
struct System {
    unsigned pivot[22]{};
    Mask repr[22]{};
    vector<Mask> kernel;
    bool reduce(unsigned& c, Mask& w) const {
        while (c) {
            int j = countr_zero(c);
            if (!pivot[j]) return false;
            c ^= pivot[j];
            w ^= repr[j];
        }
        return true;
    }
    void add(unsigned c, Mask w) {
        if (reduce(c,w)) { kernel.push_back(w); return; }
        int j = countr_zero(c);
        pivot[j] = c;
        repr[j] = w;
    }
};

bool recover(Row a, Layer& layer) {
    for (int d = 1; d < 64; d *= 2)
        for (int j = 0; j < 64; ++j) if (!(j & d)) {
            int v = a[j+d];
            a[j+d] = a[j]-v;
            a[j] += v;
        }
    for (int i = 0; i < 64; ++i) {
        if (a[i] == 64) layer.insert(i);
        else if (a[i]) return false;
    }
    return layer.valid();
}

uint64_t reached[3]{};
int n0;
void complete(const Domain& options, int level) {
    add_count(reached[level]);
    if (level == 2) throw runtime_error("inverse extension survived");
    System sys;
    Mask ternary = 0;
    Row base{};
    base[0] = n0 == 2 ? 6 : 8;
    int sums[22]{};
    for (int x = 0; x < 64; ++x) {
        bool variable = false;
        if (x) {
            require(!options[x].empty());
            int lo = 8, hi = -8;
            for (auto row : options[x]) {
                lo = min(lo,row[level]);
                hi = max(hi,row[level]);
            }
            for (auto row : options[x]) require((row[level]-lo)%8 == 0);
            base[x] = lo;
            variable = hi != lo;
            if (hi-lo == 16) { base[x] = 0; ternary |= bit(x); }
        }
        unsigned column = 0;
        int k = 0;
        for (int m = 0; m < 64; ++m) if (popcount(unsigned(m)) <= 2) {
            if ((x & m) == m) { column |= 1u << k; sums[k] += base[x]; }
            ++k;
        }
        if (variable) sys.add(column,bit(x));
    }
    unsigned rhs = 0;
    for (int j = 0; j < 22; ++j) {
        if (sums[j] % 8) return;
        if ((sums[j]/8)%2) rhs |= 1u << j;
    }
    Mask z = 0;
    if (!sys.reduce(rhs,z)) return;
    require(sys.kernel.size() < 32);
    for (unsigned i = 0; i < (1u << sys.kernel.size()); ++i) {
        if (i) z ^= sys.kernel[countr_zero(i)];
        Mask both = z & ternary;
        for (Mask neg = both; ; neg = (neg-1) & both) {
            Row a = base;
            for (Mask t = z; t; t &= t-1) {
                int x = countr_zero(t);
                a[x] += (neg & bit(x)) ? -8 : 8;
            }
            Layer layer;
            if (recover(a,layer)) {
                Domain next;
                bool ok = true;
                for (int x = 1; x < 64; ++x) {
                    for (auto row : options[x]) if (row[level] == layer.a[x]) next[x].push_back(row);
                    if (next[x].empty()) { ok = false; break; }
                }
                if (ok) complete(next,level+1);
            }
            if (!neg) break;
        }
    }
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
            for (int j = 1; j < 64; ++j)
                if (z.pairs[j]+a->pairs[j]+b->pairs[j]+c->pairs[j] > budget[j]) ok = false;
            if (!ok) continue;
            Domain options;
            for (int x = 1; x < 64; ++x) {
                auto it = table[x].find({z.a[x],a->a[x],b->a[x],c->a[x]});
                if (it == table[x].end()) { ok = false; break; }
                options[x] = it->second;
            }
            if (ok) complete(options,0);
        }
    }
}

int main() {
    prepare();
    for (int size : {2,4}) {
        n0 = size;
        fill(begin(reached),end(reached),0);
        for (auto& bucket : first) bucket.clear();
        for (auto& bucket : others) bucket.clear();
        generate(n0,0,0,{},true);
        generate(n0 == 2 ? 6 : 4,0,0,{},false);
        for (int i = 0; i < 64; ++i)
            for (const auto& z : first[i]) search(z,others[i]);
        cout << "inverse n0 " << size << " counts";
        for (auto v : reached) cout << ' ' << v;
        cout << endl;
        require(reached[0] == (size == 2 ? 59136u : 64128u));
        require(reached[1] == (size == 2 ? 1792u : 0u));
    }
}
