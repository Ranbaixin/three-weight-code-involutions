// Independent enumeration in the ambient space modulo each representative.
// C++20. No input files, native proof primitives, or external libraries.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using word = std::uint32_t;

static unsigned times(unsigned x, unsigned y) {
    unsigned z = 0;
    while (y) {
        if (y & 1) z ^= x;
        y >>= 1;
        x <<= 1;
        if (x & 32) x ^= 37;
    }
    return z;
}

static void check(bool ok) {
    if (!ok) throw std::runtime_error("enumeration failed");
}

static void analyze(unsigned exponent, unsigned slot, unsigned mark) {
    std::array<word,10> rows{};
    std::array<unsigned,32> labels{};
    unsigned triples = 0;
    for (unsigned j = 0; j < 32; ++j) {
        unsigned z = 1;
        for (unsigned k = 0; k < exponent; ++k) z = times(z,j);
        labels[j] = j ? j + (z << 5) : mark;
        for (int i = 0; i < 10; ++i)
            rows[i] |= ((labels[j] >> i) & 1u) << j;
        for (unsigned a = 0; a < j; ++a)
            for (unsigned b = 0; b < a; ++b)
                if ((labels[a]^labels[b]^labels[j]) == 0) {
                    check(b == 0);
                    ++triples;
                }
    }
    check(triples == (slot == 5 || slot == 7 || slot == 8));

    word hit = 0;
    std::array<unsigned,33> weight{};
    for (unsigned i = 0; i < 1024; ++i) {
        word w = 0;
        for (unsigned j = 0; j < rows.size(); ++j)
            if ((i >> j) & 1) w ^= rows[j];
        unsigned n = std::popcount(w);
        ++weight[n];
        if (n == 12) hit |= w;
    }
    check(weight[0] == 1 && std::popcount(~hit) == 1 + int(slot == 3));
    check(weight[12] + weight[13] == 310 && weight[16] + weight[17] == 527 &&
          weight[20] + weight[21] == 186);
    unsigned pivots = 0;
    std::array<word,32> stride{};
    for (int j = 31; j >= 0; --j) {
        unsigned p = pivots;
        while (p < rows.size() && !(rows[p] & (word(1) << j))) ++p;
        if (p == rows.size()) { stride[j] = 1; continue; }
        std::swap(rows[pivots], rows[p]);
        for (unsigned a = 0; a < rows.size(); ++a)
            if (a != pivots && (rows[a] & (word(1) << j))) rows[a] ^= rows[pivots];
        ++pivots;
    }
    check(pivots == 10);
    unsigned shift = 0;
    for (word &x : stride) if (x) x = word(1) << shift++;
    for (word row : rows) {
        int p = -1;
        word mask = 0;
        for (int j = 0; j < 32; ++j)
            if ((row >> j) & 1) {
                if (stride[j]) mask ^= stride[j];
                else { check(p == -1); p = j; }
            }
        check(p >= 0 && mask);
        stride[p] = mask;
    }
    check(shift == 22);
    constexpr unsigned n = 1u << 22;
    // Process each coordinate exactly once, visiting unordered vertex
    // pairs. Distances before the next pass use only earlier coordinates.
    std::vector<std::uint8_t> distance(n, 64);
    distance[0] = 0;
    for (word s : stride) {
        word step = std::bit_floor(s);
        for (word block = 0; block < n; block += 2*step)
            for (word x = block; x < block+step; ++x) {
                auto &u = distance[x];
                auto &v = distance[x^s];
                if (u > v+1) u = v+1;
                if (v > u+1) v = u+1;
            }
    }
    std::array<unsigned,13> layer{};
    word ones = 0;
    for (word s : stride) ones ^= s;
    check(distance[ones] == (slot ? 11 : 12));
    for (auto v : distance) {
        check(v <= distance[ones]);
        ++layer[v];
    }
    std::cout << exponent << " " << slot << " " << mark << " " << triples;
    for (int w : {12,13,16,17,20,21}) std::cout << " " << weight[w];
    for (auto size : layer) std::cout << " " << size;
    std::cout << std::endl;
}
int main() {
    std::cout << "e tag mark triples A12 A13 A16 A17 A20 A21";
    for (int d=0; d<=12; ++d) std::cout << " L" << d;
    std::cout << std::endl;
    constexpr std::array<unsigned,10> marks{0,1,32,33,65,97,193,225,257,289};
    for (unsigned e : {3u, 5u})
        for (unsigned i=0; i<marks.size(); ++i) analyze(e,i,marks[i]);
}
