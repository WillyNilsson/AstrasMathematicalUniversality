// Exhaustively rule out a linear exact-distance-two cover at lengths 10
// with codimension 5, and 14 with codimension 6. C++17 standard library only.
// After two equal columns have been translated to zero, test whether m=n-2
// columns cover every syndrome by a sum of zero, one or two of them.
// By a change of basis the first d columns may be fixed. Duplicate and zero
// columns at this stage can only reduce the set of obtainable sums, so add
// arbitrary fresh distinct nonzero columns to reach m when necessary.
#include <cstdint>
#include <iostream>
#include <vector>
#include <stdexcept>

using Word = std::uint64_t;
struct Tester {
    int rank;
    int m;
    Word all;
    std::vector<int> chosen;
    std::vector<int> rest;
    std::uint64_t cases = 0;
    std::uint64_t success = 0;

    static Word mark(int x) { return Word{1} << x; }

    explicit Tester(int d, int size) : rank(d), m(size) {
        const int syndromes = 1 << rank;
        all = syndromes == 64 ? ~Word{0} : mark(syndromes)-1;
        Word initial = mark(0);
        for (int i=0; i<d; ++i) {
            int x = 1 << i;
            initial |= mark(x);
            for (int y: chosen) initial |= mark(x^y);
            chosen.push_back(x);
        }
        for (int x=1; x<syndromes; ++x)
            if (x & (x-1)) rest.push_back(x);
        enumerate(0,initial);
    }
    void enumerate(int start, Word coverage) {
        int need = m-int(chosen.size());
        if (!need) {
            ++cases;
            if (coverage==all) ++success;
            return;
        }
        for (int i=start; i<=int(rest.size())-need; ++i) {
            const int x=rest[i];
            Word next=coverage|mark(x);
            for (int y: chosen) next |= mark(x^y);
            chosen.push_back(x);
            enumerate(i+1,next);
            chosen.pop_back();
        }
    }
    void verify() const {
        Word total=1;
        for (int j=1; j<=m-rank; ++j)
            total = total*(rest.size()+1-j)/j;
        std::cout << "n=" << m+2 << ", d=" << rank << ", cases=" << cases
                  << ", feasible=" << success << '\n';
        if (cases != total || success) throw std::runtime_error("Lower bound failed");
    }
};
int main() {
    Tester(3,3).verify();
    Tester(5,8).verify();
    Tester(6,12).verify();
}
