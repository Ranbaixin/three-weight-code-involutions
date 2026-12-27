// Full signs, rather than just the homogeneous cubic parts, in aiXiv 2612.10197v2.
// Read the eight rows from masks.txt. Check each completed map on the truth table.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

namespace {
constexpr int n = 9, size = 1 << n;
using Row = std::array<int, size>;
using Masks = std::vector<int>;

void check(bool ok, const char *label) {
    if (!ok) throw std::runtime_error(label);
}

int dot(unsigned a, unsigned b) { return std::popcount(a & b) & 1; }

Row signs(const Masks &m) {
    Row values;
    for (int x = 0; x < size; ++x) {
        values[x] = 1;
        for (int a : m)
            if ((a & x) == a) values[x] *= -1;
    }
    check(std::count(values.begin(), values.end(), 1) == 164, "positive count");
    return values;
}

Row walsh(const Row &f) {
    Row w = f;
    for (int bit = 1; bit < size; bit *= 2) {
        for (int a = 0; a < size; ++a) {
            if (a & bit) continue;
            int x = w[a], y = w[a + bit];
            w[a] = x + y;
            w[a + bit] = x - y;
        }
    }
    check(std::find(w.begin(), w.end(), 0) == w.end(), "zero Walsh coefficient");
    return w;
}

// For a linear change on the frequency side, translation signs cancel
// on every triple (u,v,u+v). The resulting classes constrain images.
Row classes(const Row &w) {
    using Type = std::array<int, 3>;
    using Key = std::pair<int, std::map<Type, int>>;
    std::map<Key, int> index;
    Row color;
    for (int u = 0; u < size; ++u) {
        Key key;
        key.first = std::abs(w[u]);
        for (int v = 0; v < size; ++v) {
            int a = w[v], b = w[u ^ v];
            ++key.second[{std::abs(a), std::abs(b), w[u]*a*b < 0}];
        }
        color[u] = index.emplace(key, index.size()).first->second;
    }
    return color;
}

class Search {
    const Row f, w, color;
    Row domain{}, image{}, phase{}, inverse{}, sizes{};
    std::array<bool, size> used{};
    std::array<std::vector<int>, n> candidates;
    std::uint64_t count = 0;

    void choose_basis() {
        for (int u = 1; u < size; ++u) ++sizes[color[u]];
        int length = 1;
        for (int d = 0; d < n; ++d) {
            int b = -1;
            for (int u = 1; u < size; ++u) {
                if (inverse[u]) continue;
                if (b < 0 || sizes[color[u]] < sizes[color[b]]) b = u;
            }
            check(b > 0, "incomplete basis");
            for (int u = 1; u < size; ++u)
                if (color[u] == color[b]) candidates[d].push_back(u);
            for (int i = 0; i < length; ++i) {
                int u = domain[i] ^ b;
                domain[length+i] = u;
                inverse[u] = length+i;
            }
            length *= 2;
        }
    }

    void verify_map() const {
        // Coordinate i of B^T x + t is <B e_i,x> + <e_i,t>.
        for (int x = 0; x < size; ++x) {
            int y = 0;
            for (int i = 0; i < n; ++i) {
                int j = inverse[1 << i];
                y |= (dot(image[j], x) ^ phase[j]) << i;
            }
            check(f[x] == f[y], "affine identity");
        }
    }

    bool extend(int length, int y) {
        int shift = (w[domain[length]] != w[y]);
        for (int i = 0; i < length; ++i) {
            int j = i + length;
            int u = domain[j], v = image[i] ^ y;
            int sign = phase[i] ^ shift;
            if (color[u] != color[v] || w[u] != (sign ? -w[v] : w[v])) return false;
            image[j] = v;
            phase[j] = sign;
        }
        return true;
    }

    void visit(int d) {
        if (d == n) {
            verify_map();
            ++count;
            return;
        }
        int length = 1 << d;
        for (int y : candidates[d]) {
            if (used[y] || !extend(length, y)) continue;
            for (int i = length; i < 2*length; ++i) used[image[i]] = true;
            visit(d+1);
            for (int i = length; i < 2*length; ++i) used[image[i]] = false;
        }
    }
public:
    explicit Search(const Row &values) : f(values), w(walsh(f)), color(classes(w)) {
        choose_basis();
        used[0] = true;
        visit(0);
    }
    std::uint64_t order() const { return count; }
};
} // namespace

int main() try {
    constexpr int expected[] = {768,27648,0,0,8064,1536,0,0};
    std::cout << "row\tfull_affine_order\n";
    std::string line;
    for (int row = 0; row < 8; ++row) {
        check(bool(std::getline(std::cin, line)), "missing row");
        check(!line.empty() && line.find_first_not_of("0123456789 ") == std::string::npos,
              "invalid row");
        std::istringstream in(line);
        Masks masks;
        while (in >> std::ws && !in.eof()) {
            unsigned a;
            check(bool(in >> a) && a < size && std::popcount(a) <= 3, "mask");
            check(std::find(masks.begin(), masks.end(), int(a)) == masks.end(), "duplicate mask");
            masks.push_back(a);
        }
        Row f = signs(masks);
        if (expected[row]) {
            auto order = Search(f).order();
            check(order == std::uint64_t(expected[row]), "full affine order");
            std::cout << row+1 << '\t' << order << '\n';
        }
    }
    check(!std::getline(std::cin, line) && std::cin.eof(), "unexpected input");
    return 0;
} catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
}
