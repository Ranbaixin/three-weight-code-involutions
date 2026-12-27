// Independent finite checks, not used by Lean. Build with C++20.
// The 32 coordinate bits are indexed by field elements in integer order.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <iterator>
#include <set>
#include <stdexcept>
#include <vector>

using Word = std::uint32_t;
using Code = std::vector<Word>;
constexpr Word ones = ~Word(0);

void check(bool ok) {
    if (!ok) throw std::logic_error("failed finite check");
}

unsigned product(unsigned x, unsigned y) {
    unsigned r = 0;
    while (x != 0) {
        if (x & 1) r ^= y;
        x >>= 1;
        y <<= 1;
        if (y & 32) y ^= 0x25;
    }
    return r;
}

// The coefficient order is (linear, power, constant).
Code code(int exponent, unsigned mask) {
    Code c;
    for (unsigned m=0; m<2048; ++m) {
        if (std::popcount(m & mask) & 1) continue;
        Word w=0;
        for (unsigned x=0; x<32; ++x) {
            unsigned q=1;
            for (int k=0; k<exponent; ++k) q=product(q,x);
            if (std::popcount(m & (x | (q << 5) | 1024u)) & 1) w |= Word(1)<<x;
        }
        c.push_back(w);
    }
    std::sort(c.begin(), c.end());
    return c;
}

Code other() {
    Code c{0};
    for (Word row : {0xaaaaaaaau,0xccccccccu,0xf0f0f0f0u,0xff00ff00u,0xffff0000u,
                     ones,0xe22e8448u,0x5cf6ca60u,0x6a9a30c0u,0x7d822828u}) {
        auto d=c;
        for (Word v : d) c.push_back(v ^ row);
    }
    std::sort(c.begin(),c.end());
    return c;
}

std::array<int,33> spectrum(const Code& c) {
    check(!c.empty() && c[0]==0 && std::adjacent_find(c.begin(),c.end())==c.end());
    std::array<int,33> a{};
    for (Word v : c) ++a[std::popcount(v)];
    for (int i=1;i<12;++i) check(!a[i]);
    return a;
}

// Gaussian elimination of the row space, followed by BFS in the quotient.
// Each generator has cost one. Every walk is a list of changed positions.
struct Layers {
    std::array<Word,32> units{};
    std::vector<unsigned char> distance;
    std::array<int,33> count{};
    Word opposite=0;
    explicit Layers(const Code& c) {
        std::array<Word,32> piv{};
        int rank=0;
        for (Word w:c) {
            while (w) {
                int i=std::countr_zero(w);
                if (!piv[i]) { piv[i]=w; ++rank; break; }
                w ^= piv[i];
            }
        }
        check((rank==10 || rank==11) && c.size()==(1u<<rank));
        for (int i=0;i<32;++i) {
            Word w=Word(1)<<i, r=0;
            for (int j=0;j<32;++j) {
                if (piv[j]) {
                    if ((w>>j)&1) w ^= piv[j];
                } else {
                    r=(r<<1)|((w>>j)&1);
                }
            }
            units[i]=r;
            opposite ^= r;
        }
        distance.assign(Word(1)<<(32-rank),255);
        distance[0]=0;
        std::vector<Word> todo{0};
        todo.reserve(distance.size());
        for (std::size_t k=0;k<todo.size();++k) {
            Word w=todo[k];
            ++count.at(distance[w]);
            for (Word u:units) {
                Word z=w^u;
                if (distance[z]!=255) continue;
                distance[z]=distance[w]+1;
                todo.push_back(z);
            }
        }
        check(todo.size()==distance.size());
    }

    int mixed() const {
        int n=0;
        for (Word x=0;x<distance.size();++x) n += distance[x]==4 && distance[x^opposite]==10;
        return n;
    }

    void six() const {
        std::vector<unsigned char> m(distance.size());
        for (int a=0;a<32;++a) for (int b=0;b<a;++b)
        for (int c=0;c<b;++c) for (int d=0;d<c;++d)
        for (int e=0;e<d;++e) for (int f=0;f<e;++f) {
            Word r=units[a]^units[b]^units[c]^units[d]^units[e]^units[f];
            check(distance[r]==6 && m[r]<3);
            ++m[r];
        }
        std::array<int,4> n{};
        for (auto k:m) ++n.at(k);
        check(n[1]==492528 && n[2]==184512 && n[3]==14880);
    }
};

int score(const Code& c) {
    // Directly test each 4-subset, without any stored certificate.
    Code heavy;
    for (Word w:c) if (std::popcount(w)==20) heavy.push_back(w);
    int r=0;
    for (int i=0;i<32;++i) for (int j=0;j<i;++j)
    for (int k=0;k<j;++k) for (int l=0;l<k;++l) {
        Word u=(1u<<i)|(1u<<j)|(1u<<k)|(1u<<l);
        r+=std::all_of(heavy.begin(),heavy.end(),[u](Word w){return (u&w)!=0;});
    }
    return r;
}

void parent(int e) {
    auto c=code(e,0);
    auto h=spectrum(c);
    check(h[12]==496 && h[16]==1054 && h[20]==496 && h[32]==1);
    Code small;
    for (Word w:c) if (std::popcount(w)==12) small.push_back(w);
    for (Word a:small) {
        std::array<int,13> hits{};
        for (Word b:small) ++hits.at(std::popcount(a&b));
        check(hits[2]==60 && hits[4]==255 && hits[6]==180 && hits[12]==1);
    }
    for (Word a:c) {
        int n=0;
        for (Word b:small) n+=std::popcount(a^b)==12;
        int w=std::popcount(a);
        check(n==(w==0 ? 496 : w==12 ? 180 : w==16 ? 120 : w==20 ? 60 : 0));
    }
    for (int i=0;i<32;++i) for (int j=0;j<=i;++j) for (int k=0;k<=j;++k) {
        Word u=(1u<<i)|(1u<<j)|(1u<<k);
        int n=0;
        for (Word a:small) n+=(a&u)==u;
        check(n==(i==k ? 186 : i==j || j==k ? 66 : 22));
    }
    Layers b(c);
    b.six();
    const std::array<int,33> profile{1,32,496,4960,35960,201376,691920,842208,320199};
    check(b.count==profile);
    std::cout<<"Parent "<<e<<" verified all "<<b.distance.size()<<" cosets\n";
}

void shared() {
    // Linear change of five field bits, read in pullback order.
    constexpr std::array<unsigned,5> image{1,29,22,17,25};
    std::array<int,32> p{};
    for (int i=0;i<32;++i)
        for (int j=0;j<5;++j) if ((i>>j)&1) p[i]^=image[j];
    check(std::set<int>(p.begin(),p.end()).size()==32);
    auto pull=[&](Code c) {
        for (Word& v:c) {
            Word r=0;
            for (int i=0;i<32;++i) r|=((v>>p[i])&1u)<<i;
            v=r;
        }
        std::sort(c.begin(),c.end());
        return c;
    };
    Code a=code(3,32), d3=code(3,0), d5=pull(code(5,0)), both;
    check(pull(code(5,32))==a);
    std::set_intersection(d3.begin(),d3.end(),d5.begin(),d5.end(),std::back_inserter(both));
    check(both==a);
}

void extension_table() {
    std::array<unsigned,10> mask{1056,1024,1056,1024,1,33,1,33,32,0};
    std::array<int,10> e{3,3,5,5,3,3,5,5,3,0};
    std::array<int,10> tau{230,930,305,1085,270,240,390,280,160,272};
    std::array<int,10> deep{1,1,1,1,1,2,1,2,2,0};
    std::array<int,10> light{246,310,246,310,240,256,240,256,240,240};
    std::array<int,10> middle{527,527,527,527,542,510,542,510,542,542};
    std::array<int,10> heavy{250,186,250,186,240,256,240,256,240,240};
    for (int i=0;i<10;++i) {
        auto c=i<9?code(e[i],mask[i]):other();
        auto a=spectrum(c);
        int t=score(c);
        check(t==tau[i] && a[12]==light[i] && a[16]==middle[i] && a[20]==heavy[i]);
        check(a[32]==(i>=4));
        Layers q(c);
        check(q.count[12]==deep[i]);
        check(std::all_of(q.count.begin()+13,q.count.end(),[](int x){return !x;}));
        if (i<4) check(q.mixed()==t && q.distance[q.opposite]==12);
        if (i==9) check(!q.count[11] && q.count[10]==856);
        std::cout<<"t="<<t<<" levels 10,11,12 = "<<q.count[10]<<","
                 <<q.count[11]<<","<<q.count[12]<<"\n";
    }
}
int main() {
    parent(3);
    parent(5);
    shared();
    extension_table();
}
