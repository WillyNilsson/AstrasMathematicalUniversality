// V67. Exact 100-slot recovery. Compile with g++ -std=c++17 -O3.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
using Int = __int128_t;
using Mask = __uint128_t;
constexpr int k=21, N=1<<k;
Int choose[101][101];

void require(bool v) {
    if (!v) throw std::logic_error("failed V67 certificate");
}
Int magnitude(Int x) { return x<0 ? -x : x; }
int bit(Mask x,int i) { return int((x>>i)&1); }
int weight(Mask x) {
    return __builtin_popcountll(uint64_t(x))+__builtin_popcountll(uint64_t(x>>64));
}
template<class T> int best(std::vector<T>& f,int start) {
    int n=int(f.size());
    for (int h=1;h<n;h*=2)
        for (int b=0;b<n;b+=2*h)
            for (int i=b;i<b+h;i++) {
                T x=f[i],y=f[i+h];
                f[i]=x+y;
                f[i+h]=x-y;
            }
    int q=start;
    for (int i=start+1;i<n;i++)
        if (magnitude(f[i])<magnitude(f[q])) q=i;
    return q;
}
struct Oracle {
    Mask hidden;
    int calls=0;
    int ask(Mask q) {
        require((weight(q)&1)==0 && (q>>100)==0);
        ++calls;
        return weight(hidden&q)&1; // 0 encodes entry 4, 1 encodes entry 0
    }
};
Mask recover(Oracle& oracle) {
    std::vector<uint8_t> w(N);
    for (int i=0;i<N;i++) w[i]=__builtin_popcount(i);
    std::array<int,99> masks{}, answers{};
    {
        std::vector<Int> f(N);
        for (int p=k;p<98;p++) {
            int r=99-p;
            Int diff[101]={};
            for (int i=0;i<=99;i++) {
                int s=50-i;
                diff[i]=(s>=0?choose[r-1][s]:0)-(s>=1?choose[r-1][s-1]:0);
            }
            for (int i=0;i<N;i++) f[i]=diff[w[i]];
            int q=best(f,0);
            // Slots 0..98 are variables. Slot 99 is the fixed-zero anchor.
            Mask query=(Mask(1)<<p)|q;
            if (weight(query)&1) query|=Mask(1)<<99;
            int ans=oracle.ask(query);
            masks[p]=q;
            answers[p]=ans;
            for (int i=0;i<N;i++) w[i]+=ans^__builtin_parity(i&q);
        }
    }
    std::vector<std::pair<int,int>> points;
    for (int i=0;i<N;i++) if (w[i]==49 || w[i]==50) points.emplace_back(i,i);
    std::cout<<"after 77 queries "<<points.size()<<" candidates";
    require(!points.empty() && points.size()<=339604);
    std::vector<int> coords;
    for (int i=0;i<k;i++) coords.push_back(i);
    while (points.size()>1) {
        int d=int(coords.size());
        require(d>=3);
        std::vector<int> f(1<<d);
        for (auto v:points) f[v.first]=1;
        int q=best(f,1),p=31-__builtin_clz(q);
        Mask query=0;
        for (int i=0;i<d;i++) if (q>>i&1) query|=Mask(1)<<coords[i];
        if (weight(query)&1) query|=Mask(1)<<99;
        int ans=oracle.ask(query);
        std::vector<std::pair<int,int>> child;
        for (auto [x,original]:points)
            if (__builtin_parity(q&x)==ans)
                child.emplace_back((x&((1<<p)-1))|((x>>(p+1))<<p),original);
        coords.erase(coords.begin()+p);
        points.swap(child);
    }
    require(points.size()==1 && oracle.calls<=96);
    int i=points.front().second;
    Mask x=i;
    for (int p=k;p<98;p++)
        if (answers[p]^__builtin_parity(i&masks[p])) x|=Mask(1)<<p;
    if (w[i]==49) x|=Mask(1)<<98;
    return x;
}
int main(int argc,char** argv) {
    for (int i=0;i<=100;i++) {
        choose[i][0]=1;
        for (int j=1;j<=i;j++) choose[i][j]=choose[i-1][j]+choose[i-1][j-1];
    }
    std::mt19937 gen(67);
    std::vector<int> slots;
    for (int i=0;i<100;i++) slots.push_back(i);
    int cases=argc>1?std::stoi(argv[1]):3;
    for (int j=0;j<cases;j++) {
        Mask x=0;
        if (j>=2) std::shuffle(slots.begin(),slots.end(),gen);
        for (int i=0;i<50;i++) x|=Mask(1)<<(j==1?2*i+1:slots[i]);
        Oracle oracle{x};
        auto start=std::chrono::steady_clock::now();
        Mask y=recover(oracle);
        require(y==x || (x^y)==(Mask(1)<<100)-1);
        std::cout<<", total "<<oracle.calls<<", correct, seconds "
                 <<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<std::endl;
    }
}
