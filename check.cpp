// Independent exhaustive check. Input is the mathematical parameters only.
// Each pair of binary digits encodes an element of the field of four elements.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <unordered_set>
#include <vector>

using namespace std;
using Mask = uint32_t;
using Four = array<uint8_t, 4>;

// Simultaneously multiply every digit by w. The binary matrix is symmetric.
int rotate3(int x) { return ((x & 0x55) << 1) ^ (x & 0xaa) ^ ((x & 0xaa) >> 1); }
int canon(int x) { return min({x, rotate3(x), rotate3(rotate3(x))}); }
int times(int x, int a) {
    return ((a & 1) ? x : 0) ^ ((a & 2) ? rotate3(x) : 0);
}
// Both binary functionals vanish precisely when the whole coordinate triple is zero.
bool incident(int p, int h) {
    return !(popcount(unsigned(p & h)) % 2 || popcount(unsigned(rotate3(p) & h)) % 2);
}

vector<int> points(int d) {
    vector<int> result;
    for (int x = 0; x < (1 << (2*d)); ++x)
        if (canon(x) == x) result.push_back(x);
    return result;  // includes zero
}

namespace one {
const auto pts = points(4);
constexpr Four axes{1, 4, 16, 64};
int hit[256][256], signature[256];
vector<Four> buckets[65536];
unordered_set<Mask> covered;

Mask pack(Four a) {
    sort(a.begin(), a.end());
    Mask v = 0;
    for (int p : a) v = 256*v + p;
    return v;
}

// Record every presentation of this half containing the four standard axes.
// No distinguished fifth column. No use of the Python representative list.
void cover(Four extra) {
    int all[8];
    copy(axes.begin(), axes.end(), all);
    copy(extra.begin(), extra.end(), all+4);
    for (unsigned set = 0; set < 256; ++set) if (popcount(set) == 4) {
        Four basis{}, rest{};
        int i = 0, j = 0;
        for (int k = 0; k < 8; ++k)
            if (set >> k & 1) basis[i++] = all[k]; else rest[j++] = all[k];
        int coord[256]{};
        bool independent = true;
        for (int v = 1; v < 256; ++v) {
            int x = 0;
            for (int k = 0; k < 4; ++k) x ^= times(basis[k], (v >> (2*k)) & 3);
            if (!x) { independent = false; break; }
            coord[x] = v;
        }
        if (!independent) continue;
        array<int,4> order{axes[0],axes[1],axes[2],axes[3]};
        do {
            // A common nonzero scale has no effect on a projective point.
            for (int a = 1; a <= 3; ++a) for (int b = 1; b <= 3; ++b)
                for (int c = 1; c <= 3; ++c) {
                    int dest[] = {order[0], times(order[1],a), times(order[2],b), times(order[3],c)};
                    Four image{};
                    for (int r = 0; r < 4; ++r) {
                        int x = 0;
                        for (int k = 0; k < 4; ++k)
                            x ^= times(dest[k], (coord[rest[r]] >> (2*k)) & 3);
                        image[r] = canon(x);
                    }
                    covered.insert(pack(image));
                }
        } while (next_permutation(order.begin(), order.end()));
    }
}

int parity(Four a) {
    return signature[a[0]] ^ signature[a[1]] ^ signature[a[2]] ^ signature[a[3]];
}
int count_on(Four a, int h) {
    return hit[h][a[0]] + hit[h][a[1]] + hit[h][a[2]] + hit[h][a[3]];
}

int check_complements(Four extra) {
    int required = parity(axes) ^ parity(extra);
    int a[256]{};
    vector<int> planes;
    for (int h : pts) if (h) {
        a[h] = count_on(axes,h) + count_on(extra,h);
        if (a[h] % 4 == 0) planes.push_back(h);
    }
    for (int h : pts) if (h && a[h] % 4) planes.push_back(h);
    int candidates = 0;
    for (int i = 0; i < 65536; ++i) {
        const auto& right = buckets[i ^ required];
        for (Four left : buckets[i]) {
            // B is sorted. Its first four and last four entries give a unique split.
            auto start = lower_bound(right.begin(), right.end(), Four{left[3],0,0,0});
            for (auto it = start; it != right.end(); ++it) {
                bool ok = true, all_weights = true;
                for (int h : planes) {
                    int b = count_on(left,h) + count_on(*it,h);
                    if ((a[h]+b) % 2 || (a[h] % 4 == 0 && b != 2)) { ok = false; break; }
                    int w = 32 - 2*(a[h]+b);
                    int z = 24 + 2*(a[h]-b);
                    if (w < 20 || w > 28 || z < 20 || z > 28) all_weights = false;
                }
                if (ok) {
                    ++candidates;
                    if (all_weights) throw runtime_error("fixed dimension 1: surviving complement");
                }
            }
        }
    }
    return candidates;
}

void run() {
    // Hash quarters by parity on just 16 planes. Check all remaining planes explicitly.
    vector<int> tests(axes.begin(), axes.end());
    for (int i : axes) for (int j : axes) if (i < j) {
        tests.push_back(i ^ j);
        tests.push_back(i ^ rotate3(j));
    }
    for (int p : pts) {
        for (int h : pts) hit[h][p] = incident(p,h);
        for (int h : tests) signature[p] = 2*signature[p] + incident(p,h);
    }
    for (int a : pts) for (int b : pts) if (a <= b)
        for (int c : pts) if (b <= c) for (int d : pts) if (c <= d) {
            Four q{uint8_t(a),uint8_t(b),uint8_t(c),uint8_t(d)};
            buckets[parity(q)].push_back(q);
        }
    int forms = 0, reps = 0, candidates = 0;
    for (const auto& bucket : buckets) for (Four a : bucket) {
        if (any_of(pts.begin()+1, pts.end(), [&](int h) {
                return count_on(axes,h) + count_on(a,h) > 4;
            })) continue;
        ++forms;
        if (covered.contains(pack(a))) continue;
        ++reps;
        cover(a);
        if (!covered.contains(pack(a))) throw runtime_error("basis change lost a representative");
        candidates += check_complements(a);
    }
    if (covered.size() != size_t(forms)) throw runtime_error("basis orbit count mismatch");
    cout << "fixed_one basis_forms=" << forms << " representatives=" << reps
         << " candidates=" << candidates << " survivors=0" << endl;
}
}  // namespace one

namespace three {
const auto pts = points(3);
Mask through[22], line[21], admissible[6561];
int counts[22], pairs[8][2], on[21][22];
long long multisets = 0, matched = 0;

void make_table() {
    // Enumerate all 8! assignments and collapse only identical sets of seven tests.
    array<int,8> labels{0,1,2,3,4,5,6,7};
    vector<array<int,7>> tests;
    do {
        array<int,7> t{};
        for (int u = 1; u < 8; ++u) for (int i = 0; i < 8; ++i)
            if (popcount(unsigned(u & labels[i])) % 2) t[u-1] |= 1 << i;
        // Complementing an entire test sends weight w to 48-w.
        for (int& mask : t) mask = min(mask, 255-mask);
        sort(t.begin(), t.end());
        tests.push_back(t);
    } while (next_permutation(labels.begin(), labels.end()));
    sort(tests.begin(), tests.end());
    tests.erase(unique(tests.begin(), tests.end()), tests.end());
    if (tests.size() != 30) throw runtime_error("unexpected label count");
    for (int id = 0; id < 6561; ++id) {
        for (size_t t = 0; t < tests.size(); ++t) {
            bool ok = true;
            for (int mask : tests[t]) {
                int w = 0, x = id;
                for (int i = 0; i < 8; ++i, x /= 3) {
                    int weight = 2*(2 - x%3);  // two triples before taking complements
                    w += (mask >> i & 1) ? 6-weight : weight;
                }
                if (w != 20 && w != 24 && w != 28) { ok = false; break; }
            }
            if (ok) admissible[id] |= 1u << t;
        }
    }
}

void pair_up(int depth, int i, int first, Mask forbidden) {
    if (depth == 8) {
        ++matched;
        Mask choices = (1u << 30) - 1;
        for (int h = 0; h < 21; ++h) {
            int id = 0;
            for (int k = 7; k >= 0; --k)
                id = 3*id + on[h][pairs[k][0]] + on[h][pairs[k][1]];
            choices &= admissible[id];
            if (!choices) return;
        }
        throw runtime_error("fixed dimension 3: surviving labeling");
    }
    while (!counts[i]) first = ++i;
    --counts[i];
    for (int j = first; j < 22; ++j) if (counts[j]) {
        Mask both = through[i] & through[j];
        if (both & forbidden) continue;
        pairs[depth][0] = i;
        pairs[depth][1] = j;
        --counts[j];
        pair_up(depth+1, i, j, forbidden | both);
        ++counts[j];
    }
    ++counts[i];
}

void run() {
    make_table();
    for (int h = 0; h < 21; ++h) for (int p = 0; p < 22; ++p)
        if (incident(pts[p],pts[h+1])) {
            line[h] |= 1u << p;
            through[p] |= 1u << h;
            on[h][p] = 1;
        }
    // No projective symmetry reduction in this branch.
    vector<Mask> doubles[9];
    for (Mask t = 0; t < (1u<<22); ++t)
        if (popcount(t) <= 8) doubles[popcount(t)].push_back(t);
    for (Mask s = 0; s < (1u<<22); ++s) {
        if (popcount(s) > 16 || popcount(s) % 2) continue;
        int odd[21], h = 0;
        for (; h < 21; ++h) {
            odd[h] = popcount(s & line[h]);
            if (odd[h] % 2 || odd[h] > 6) break;
        }
        if (h != 21) continue;
        for (Mask t : doubles[8 - popcount(s)/2]) {
            Mask forbidden = 0;
            for (h = 0; h < 21; ++h) {
                int total = odd[h] + 2*popcount(t & line[h]);
                if (total < 2 || total > 6) break;
                if (total == 4) forbidden |= 1u << h;
            }
            if (h != 21) continue;
            ++multisets;
            for (int p = 0; p < 22; ++p) counts[p] = ((s >> p) & 1) + 2*((t >> p) & 1);
            pair_up(0, 0, 0, forbidden);
        }
    }
    cout << "fixed_three multisets=" << multisets << " pairs=" << matched
         << " survivors=0" << endl;
}
}  // namespace three

int main() {
    try {
        one::run();
        three::run();
    } catch (const exception& e) {
        cerr << e.what() << endl;
        return 1;
    }
}
