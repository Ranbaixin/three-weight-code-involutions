// Count stabilizers of the four leading forms with a weight-164 extension.
// This cross-check is independent of the Burnside count.
#include <array>
#include <bit>
#include <iostream>
#include <sstream>
#include <vector>
#include <cstdint>

#include <limits>
#include <stdexcept>
using namespace std;
static_assert(numeric_limits<int>::digits >= 31 && numeric_limits<unsigned>::digits >= 32);
void add_count(uint64_t& count, uint64_t delta = 1) {
    if (delta > numeric_limits<uint64_t>::max() - count)
        throw overflow_error("counter overflow");
    count += delta;
}
array<int,512> f, rank_value, weight;
array<vector<int>,10> colors;
int basis[9], image[9], source[512], target[512];
uint64_t total;

int three(int u, int v, int w) {
    return f[u]^f[v]^f[w]^f[u^v]^f[v^w]^f[u^w]^f[u^v^w];
}

void prepare() {
    for (auto& c : colors) c.clear();
    for (int u = 0; u < 512; ++u) {
        int zero = 0;
        for (int v = 0; v < 512; ++v) {
            int mask = 0;
            for (int k = 1; k < 512; k *= 2)
                if (three(u,v,k)) mask |= k;
            zero += mask == 0;
        }
        rank_value[u] = 9 - countr_zero(unsigned(zero));
        colors[rank_value[u]].push_back(u);
    }
    // Choose a basis with rare contraction ranks in its successive cosets.
    array<bool,512> used{};
    used[0] = true;
    for (int d = 0; d < 9; ++d) {
        int best = 0;
        for (int u = 1; u < 512; ++u) if (!used[u]) {
            weight[u] = 0;
            for (int j = 0; j < (1<<d); ++j)
                weight[u] += int(colors[rank_value[u^source[j]]].size());
            if (!best || weight[u] < weight[best] ||
                (weight[u] == weight[best] && colors[rank_value[u]].size() <
                                               colors[rank_value[best]].size())) best = u;
        }
        basis[d] = best;
        for (int j = 0; j < (1<<d); ++j) {
            source[j+(1<<d)] = best^source[j];
            used[best^source[j]] = true;
        }
    }
}

void count_maps(int d) {
    if (d == 9) { add_count(total); return; }
    for (int v : colors[rank_value[basis[d]]]) {
        bool ok = true;
        for (int j = 0; j < d && ok; ++j) {
            for (int i = 0; i < j; ++i)
                if (three(basis[d],basis[i],basis[j]) != three(v,image[i],image[j])) {
                    ok = false;
                    break;
                }
        }
        if (!ok) continue;
        for (int j = 0; j < (1<<d); ++j) {
            int u = target[j]^v;
            if (u == 0 || rank_value[u] != rank_value[source[j+(1<<d)]]) {
                ok = false;
                break;
            }
            target[j+(1<<d)] = u;
        }
        if (ok) { image[d] = v; count_maps(d+1); }
    }
}

int main() {
    for (string line; getline(cin,line); ) {
        istringstream in(line);
        // One cubic support per line, supplied by mass.py.
        f.fill(0);
        for (int m; in >> m; )
            for (int x = 0; x < 512; ++x) f[x] ^= (x & m) == m;
        prepare();
        total = 0;
        count_maps(0);
        cout << total << endl;
    }
}
