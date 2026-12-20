// Optional heuristic for two-flip templates. Compile as C++17.
// Changes to shuffle or floating point across platforms may produce
// other witnesses. The published data and the exact checks are separate.
#include <algorithm>
#include <array>
#include <cmath>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

struct Search {
    int n, d, s, q, holes;
    std::vector<int> columns, targets, count;
    std::mt19937 gen;

    int pick(int bound) { return int(gen() % bound); }
    double uniform() { return (gen()+0.5) / 4294967296.; }

    void reset(int seed) {
        gen.seed(seed);
        columns.assign(n, 0);
        targets.assign(s, 0);
        count.assign(q, 0);
        for (int i=1; i<n; ++i) columns[i] = i<=d ? 1<<(i-1) : pick(q);
        for (int i=1; i<s; ++i) targets[i] = i<=d ? 1<<(i-1) : pick(q);
        std::shuffle(columns.begin()+1, columns.end(), gen);
        for (int i=1; i<n; ++i)
            for (int j=0; j<i; ++j)
                for (int t: targets) ++count[columns[i]^columns[j]^t];
        holes = int(std::count(count.begin(), count.end(), 0));
    }

    // Only the triples containing a changed entry need new counts.
    void replace(int j, int value) {
        int &old = j<n ? columns[j] : targets[j-n];
        auto change = [&](int prefix) {
            holes += --count[prefix^old] == 0;
            holes -= count[prefix^value]++ == 0;
        };
        if (j<n) {
            for (int i=0; i<n; ++i)
                if (i!=j) for (int t: targets) change(columns[i]^t);
        } else {
            for (int i=1; i<n; ++i)
                for (int l=0; l<i; ++l) change(columns[i]^columns[l]);
        }
        old = value;
    }

    static void printList(const std::vector<int>& a) {
        std::cout << '[';
        for (size_t i=0; i<a.size(); ++i) std::cout << (i ? "," : "") << a[i];
        std::cout << ']';
    }

    bool found(int attempt, int step) const {
        std::cout << "{\"n\":" << n << ",\"d\":" << d << ",\"attempt\":" << attempt
                  << ",\"step\":" << step << ",\"columns\":";
        printList(columns);
        std::cout << ",\"targets\":";
        printList(targets);
        std::cout << "}\n";
        return true;
    }

    bool solve(int length, int bits, int targetCount, int steps, int attempts) {
        if (length<2 || length>128 || bits<1 || bits>20 || targetCount<1 || targetCount>256
            || steps<1 || steps>100000000 || attempts<1 || attempts>100000)
            throw std::invalid_argument("Check n, d, number of targets, steps and attempts.");
        n=length; d=bits; s=targetCount; q=1<<d;
        int best=q;
        for (int a=0; a<attempts; ++a) {
            reset(123456+n*1221+d*26+s*645+a*3319);
            for (int step=0; step<steps; ++step) {
                best=std::min(best,holes);
                if (!holes) return found(a,step);
                // Fix one zero column and one zero target by translation.
                int j = (s<=1 || pick(4)) ? pick(n-1)+1 : n+1+pick(s-1);
                int old = j<n ? columns[j] : targets[j-n];
                int value = pick(q);
                if (pick(5)<3) {
                    int y=pick(q);
                    while (count[y]) y=(y+1)%q;
                    if (j<n) {
                        int i=pick(n-1);
                        if (i>=j) ++i;
                        value=y^columns[i]^targets[pick(s)];
                    } else {
                        int i=pick(n), l=pick(n-1);
                        if (l>=i) ++l;
                        value=y^columns[i]^columns[l];
                    }
                }
                if (value==old) continue;
                int cost=holes;
                replace(j,value);
                if (holes>cost) {
                    double temp=0.15*std::sqrt(double(s)*n)*std::pow(0.055,double(step)/steps);
                    if (uniform()>std::exp((cost-holes)/temp)) replace(j,old);
                }
            }
            if (!holes) return found(a,steps);
            best=std::min(best,holes);
        }
        std::cerr << "No witness found. Fewest holes seen: " << best << '\n';
        return false;
    }
};

int main(int argc, char **argv) {
    Search search;
    if (argc==1) {
        for (auto spec: {std::array<int,5>{9,7,6,125000,300}, {10,7,6,70000,10},
                        {12,8,7,70000,10}, {13,8,6,70000,10}, {14,9,9,125000,300}}) {
            if (!search.solve(spec[0],spec[1],spec[2],spec[3],spec[4])) return 1;
        }
        return 0;
    }
    if (argc!=6) {
        std::cerr << "Usage: search [length bits targets steps attempts]\n";
        return 2;
    }
    try {
        return search.solve(std::stoi(argv[1]),std::stoi(argv[2]),std::stoi(argv[3]),
                            std::stoi(argv[4]),std::stoi(argv[5])) ? 0 : 1;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
}
