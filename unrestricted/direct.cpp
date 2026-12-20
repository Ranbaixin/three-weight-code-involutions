// Independent column search. Generate actual subsets, without solving for
// missing Walsh coefficients. Only six forbidden differences are needed.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <unordered_map>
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
using Key = uint64_t;
constexpr int order[] = {0,1,2,4,3,5,6};
Mask negative[64]; // low-bit masks of points with dot product one
int h[64], f[64];
int character(int x, int y) { return 1-2*(popcount(unsigned(x & y)) % 2); }
int value(Mask s, int x) { return popcount(s) - 2*popcount(s & negative[x]); }

// membership[d][code] is a mask of the frequencies x allowing this prefix.
array<unordered_map<int,Mask>,8> membership;
void prepare() {
    for (int x = 1; x < 64; ++x) {
        for (int i = 0; i < 64; ++i)
            if (character(x,i) < 0) negative[x] |= Mask(1) << i;
        for (int i = 0; i < 3; ++i) if (!((x >> (2*i)) & 3)) h[x] |= 1 << i;
        // Interleave the bits of X,Y. P=1 means the sign is positive.
        int positive = !(x & 21);
        positive ^= !(x & 42);
        positive ^= popcount(unsigned(h[x])) % 2;
        f[x] = 2*positive-1;
        for (int signs = 0; signs < 256; ++signs) {
            int code = 0, d = 0;
            for (int y : order) {
                int a = 0;
                for (int t = 0; t < 8; ++t)
                    if (f[x] * character(h[x], t) < 0)
                        a += character(t, y) * ((signs >> t & 1) ? -1 : 1);
                code = 9*code + (a+8)/2;
                membership[++d][code] |= Mask(1) << x;
            }
        }
    }
}

struct Half {
    Mask points = 0, neighbors = 0;
    int ones = 0;
};
void halves(int k, int start, int parity, Half a, vector<Half>& output) {
    if (k == 0) { output.push_back(a); return; }
    for (int i = start; i < 64; ++i) {
        if (character(21,i) != parity || (a.neighbors >> i & 1)) continue;
        Half b = a;
        b.points |= Mask(1) << i;
        b.ones += character(42,i) < 0;
        for (int j = 1; j < 64; j *= 2) b.neighbors |= Mask(1) << (i^j);
        halves(k-1,i+1,parity,b,output);
    }
}

// Every layer is balanced on 21 and 42 and has no unit difference.
template<class Emit>
void subsets(int n, Emit emit) {
    vector<Half> a, b;
    halves(n/2,0, 1,{},a);
    halves(n/2,0,-1,{},b);
    for (auto l : a) for (auto r : b)
        if (l.ones+r.ones == n/2 && !(l.neighbors & r.points))
            emit(l.points | r.points);
}

using Index = unordered_map<Key,vector<Mask>>;
array<Index,7> layers;
vector<int> projections[7];
int partner[7][64];
int checksum(Mask s) {
    int t = 0;
    for (; s; s &= s-1) t ^= countr_zero(s);
    return t;
}
using Tuple = array<Mask,7>;
Key project(int d, Mask s, const Tuple* previous) {
    // For equal layer XOR, a_{y+h}(x) = -f(x) a_y(x) determines
    // the same base-5 key from any compatible tuple of earlier layers.
    Key key = checksum(s);
    for (int x : projections[d]) {
        int a = previous ? -f[x]*value((*previous)[partner[d][x]],x) : value(s,x);
        if (a < -4 || a > 4) return 0;
        key = key*5 + (a+4)/2;
    }
    return key+1;
}
using Profile = array<int,64>;
array<uint64_t,8> counts{};
int stop;
void join(int d, Tuple& t, const Profile& prefix) {
    add_count(counts[d]);
    if (d == stop) throw runtime_error("column extension found");
    Key key = project(d,t[0],&t);
    auto bucket = layers[d].find(key);
    if (bucket == layers[d].end()) return;
    for (Mask s : bucket->second) {
        Profile next{};
        bool possible = true;
        for (int x = 1; x < 64; ++x) {
            next[x] = 9*prefix[x] + (value(s,x)+8)/2;
            auto it = membership[d+1].find(next[x]);
            if (it == membership[d+1].end() || !(it->second >> x & 1)) {
                possible = false;
                break;
            }
        }
        if (possible) {
            t[d] = s;
            join(d+1,t,next);
        }
    }
}
void run(int n) {
    stop = n == 2 ? 7 : 6;
    for (auto& idx : layers) idx.clear();
    for (auto& c : counts) c = 0;
    subsets(n, [](Mask s) {
        if (s & 1) layers[0][1].push_back(s);
    });
    for (int k : {4,6,8}) {
        vector<int> group;
        for (int d = 1; d < stop; ++d) if (k == (n == 2 ? 6 : d < 4 ? 4 : 8))
            group.push_back(d);
        if (group.empty()) continue;
        subsets(k, [&](Mask s) {
            for (int d : group) {
                auto key = project(d,s,nullptr);
                if (key) layers[d][key].push_back(s);
            }
        });
    }
    Tuple t{};
    join(0,t,{});
    cout << "direct n0 " << n << " counts";
    for (int d = 1; d <= stop; ++d) cout << ' ' << counts[d];
    cout << endl;
    constexpr array<uint64_t,8> size_two{1,16,2552,53312,290304,11520,768,0};
    constexpr array<uint64_t,8> size_four{1,3589,19808,90528,274176,2048,0,0};
    if (counts != (n == 2 ? size_two : size_four))
        throw runtime_error("unexpected direct prefix counts");
}
int main() {
    prepare();
    // A subset of the forced values is enough for indexing. All 63
    // frequencies are tested on every match before the next recursion.
    for (int d = 1; d < 7; ++d) {
        for (int x = 1; x < 64; ++x) for (int j = 0; j < d; ++j)
            if (h[x] == (order[d]^order[j]) && projections[d].size() < 15) {
                projections[d].push_back(x);
                partner[d][x] = j;
            }
    }
    run(2);
    run(4);
}
