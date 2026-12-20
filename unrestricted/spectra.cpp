// Exhaust quadratic and affine terms for the surviving cubic parts.
// File format from catalogue.py: index, correlation bound, degree-three masks.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <sstream>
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
using Half = array<int16_t, 256>;
using Table = array<int, 512>;

void check(bool condition, const char* message) {
    if (!condition) throw runtime_error(message);
}

int parity(int x) { return popcount(unsigned(x)) & 1; }
int sign_bit(int b) { return 1 - 2*b; }

template <class Row>
void transform(Row& a) {
    int size = int(a.size());
    for (int d = 1; d < size; d *= 2)
        for (int start = 0; start < size; start += 2*d)
            for (int i = start; i < start+d; ++i) {
                int b = a[i+d];
                a[i+d] = a[i] - b;
                a[i] += b;
            }
}

int shear(int x, int mask) { return x ^ (parity(x & mask) << 8); }

// The nine translations act linearly on the coefficients of the quadratic
// part, up to terms of degree at most one. Find nine pivot monomials among
// the first eight variables, changing the last coordinate if necessary.
vector<int> free_terms(const Table& f) {
    array<int, 9> pivots{};
    vector<int> result;
    for (int m = 1; m < 256; ++m) if (popcount(unsigned(m)) == 2) {
        int v = 0;
        for (int k = 1; k < 512; k *= 2) {
            // Coefficient of the pair m in the derivative in direction k.
            int product = 1;
            for (int t = m; ; t = (t-1) & m) {
                product *= f[t] * f[t^k];
                if (!t) break;
            }
            if (product == -1) v |= k;
        }
        while (v) {
            int j = countr_zero(unsigned(v));
            if (!pivots[j]) { pivots[j] = v; break; }
            v ^= pivots[j];
        }
        if (!v) result.push_back(m);
    }
    return result;
}

Table model() {
    // In each pair of low bits, h_i tests whether that pair is 00.
    constexpr int base[] = {2,3,6,7,10,12,16,19,21,36,40,42,48,50,52};
    Table result{};
    for (int x = 0; x < 512; ++x) {
        int p = 0;
        for (int m : base) p ^= (x & m) == m;
        for (int i = 0; i < 3; ++i)
            if ((x & (3 << (2*i))) == 0) p ^= (x >> (6+i)) & 1;
        result[x] = sign_bit(p);
        // Change the last three coordinates to the symmetric normal form.
        int t = (x >> 6) ^ parity(x & 20) ^ (parity(x & 6) << 2);
        int positive = !(x & 21);
        positive ^= !(x & 42);
        for (int i = 0; i < 3; ++i)
            positive ^= !(x & (3 << (2*i))) && !(t & (1 << i));
        check(result[x] == 2*positive-1, "normal form mismatch");
    }
    return result;
}

struct Counters {
    uint64_t candidates = 0, accepted = 0;
};

// The two half spectra change independently by a frequency shift and a sign.
// The linear terms multiplied by the last input bit allow independent shifts.
void candidate(const Half& p, const Half& q, int i, int j, int a, int b,
               int mask, Counters& counts) {
    add_count(counts.candidates);
    Table w{};
    int center = 0;
    for (int u = 0; u < 512; ++u) {
        w[u] = a*p[i ^ (u & 255)] + ((u & 256) ? -b : b)*q[j ^ (u & 255)];
        if (has_single_bit(unsigned(u)) && (w[u]-8) % 32) center |= u;
    }
    // Record the uncentered exponent in the original coordinates. Mobius
    // inversion on the subset lattice recovers its square-free coefficients.
    Table values = w, coefficients{};
    transform(values);
    for (int x = 0; x < 512; ++x) {
        check(abs(values[x]) == 512, "non-Boolean table");
        coefficients[x] = values[shear(x,mask)] < 0;
    }
    for (int d = 1; d < 512; d *= 2)
        for (int x = 0; x < 512; ++x) if (x & d) coefficients[x] ^= coefficients[x^d];
    cout << "ANF";
    for (int x = 0; x < 512; ++x) if (coefficients[x]) cout << ' ' << x;
    cout << '\n';
    // Undo the input translation. Each basis frequency determines one bit.
    for (int u = 0; u < 512; ++u) {
        w[u] *= sign_bit(parity(u & center));
        if ((w[u]-8) % 32 || w[u] > 72) return;
    }
    transform(w);
    if (w[0] != 512) return;
    const Table target = model();
    for (int x = 0; x < 512; ++x)
        check(w[shear(x,mask)] == 512*target[x], "unexpected sign survives");
    add_count(counts.accepted);
}

int peak(const Half& a) {
    int maximum = 0;
    for (int x : a) maximum = max(maximum, abs(x));
    return maximum;
}

Counters scan(int index, const vector<int>& terms) {
    Table original{}, f{};
    for (int x = 0; x < 512; ++x) {
        int p = 0;
        for (int m : terms) p ^= (x & m) == m;
        original[x] = sign_bit(p);
    }
    vector<int> free;
    int mask = 0;
    for (; mask < 256; ++mask) {
        for (int x = 0; x < 512; ++x) f[x] = original[shear(x,mask)];
        free = free_terms(f);
        if (free.size() == 19) break;
    }
    check(mask < 256, "no rank-nine translation chart");
    Half left{}, right{};
    array<Half,19> tables{};
    for (int x = 0; x < 256; ++x) {
        left[x] = f[x];
        right[x] = f[x+256];
        for (int k = 0; k < 19; ++k)
            tables[k][x] = sign_bit((x & free[k]) == free[k]);
    }
    Counters counts;
    int maximum = 0;
    for (unsigned step = 0; step < (1u<<19); ++step) {
        if (step) {
            const Half& m = tables[countr_zero(step)];
            for (int x = 0; x < 256; ++x) {
                left[x] *= m[x];
                right[x] *= m[x];
            }
        }
        Half p = left, q = right;
        transform(p);
        transform(q);
        int l = peak(p), r = peak(q);
        maximum = max(maximum, l+r);
        if (l+r < 184) continue;
        for (int i = 0; i < 256; ++i) if (abs(p[i])+r >= 184)
            for (int j = 0; j < 256; ++j) if (abs(p[i])+abs(q[j]) >= 184)
                for (int a : {-1,1}) for (int b : {-1,1})
                    if (a*p[i]+b*q[j] == -184)
                        candidate(p, q, i, j, a, b, mask, counts);
    }
    cout << "form " << index << " shear " << mask << " peak " << maximum
         << " matches " << counts.candidates << " accepted " << counts.accepted << '\n';
    return counts;
}

int main() {
    uint64_t forms = 0, matches = 0, accepted = 0;
    for (string line; getline(cin,line); ) {
        istringstream in(line);
        int index, bound;
        check(bool(in >> index >> bound) && bound >= 184*184, "bad input");
        vector<int> terms;
        for (int m; in >> m; ) {
            check(m > 0 && m < 512 && popcount(unsigned(m)) == 3, "bad term");
            terms.push_back(m);
        }
        check(in.eof(), "trailing input");
        auto counts = scan(index, terms);
        add_count(matches, counts.candidates);
        add_count(accepted, counts.accepted);
        add_count(forms);
    }
    check(forms == 7 && matches == 8 && accepted == 1, "unexpected spectrum totals");
}
