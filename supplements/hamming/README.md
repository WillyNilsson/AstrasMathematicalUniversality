# Hamming coverings after v1

[Published paper](https://certxiv.org/abs/certxiv:2612.00134v1) · [Clarifications, references and verification receipts](REVIEW.md) · [Formal rates](../../Astra/LogRate.lean) · [Finite examples](../../Astra/SmallCover.lean) · [112-bit example](../../Astra/Numerical.lean)

This branch contains follow-up work. The certXiv submission and review concern [the original release](https://github.com/WillyNilsson/AstrasMathematicalUniversality/tree/a71370d8ede5dd55711c5b81d284b4e0a88cf5b5). The additional theorems below have their own Lean checks. No assertion of priority or optimality of the finite examples is intended.

## Rates and thresholds

For fixed $r\ge2$ write $\rho_r(n)$ for either of the two minimum densities, exact spheres or ordinary balls, with arbitrary binary centers. The new estimate is

$$
0\le \rho_r(n)-1 =
O_r\left(\left(\frac{\log\log n}{\log n}\right)^{1/(r+1)^2}\right).
$$

The quantifier is over all sufficiently large integer lengths. At radius two this is a ninth root, including the iterated logarithm. A second bound gives the simpler $O((\log n)^{-1/10})$. These estimates concern the optimum, irrespective of how a code is found.

| Step | Radius | Pure log denominator | At $r=2$ |
| --- | --- | --- | --- |
| [Original draft bound](../../Astra/Rate.lean) | $r\ge1$ | $8(r+1)^2$ | 72 |
| [Published v1](../../Astra/Rate.lean) | $r\ge1$ | $(3r+8)(r+1)$ | 42 |
| [Second field](../../Astra/NarrowRate.lean) | $r\ge1$ | $2r^2+6r+3$ | 23 |
| [Greedy targets](../../Astra/TargetRate.lean) | $r\ge2$ | $(r+1)^2+1$ | 10 |

* [Interpolation](../../Astra/Lift.lean) replaces a bit position by a block indexed by a second finite field. The extra syndrome coordinates can be prescribed by solving a Vandermonde system on the witnessed positions. [Two scales](../../Astra/Narrow.lean) allow the initial block count to range only from $D$ to $2D-1$. [Inflate](../../Astra/Inflate.lean) also applies this idea directly to arbitrary exact codes.
* [Fresh supports](../../Astra/Fresh.lean) and [greedy weighting](../../Astra/Potential.lean) feed into the [matching proof](../../Astra/Matching.lean). A single target label can extend many deficient rows at once. The missed proportion of rows is at most $\exp(-q/(20u^2))$ for the parameters given there. This is a bound on the first stage alone. The simultaneous lift can still fail on some edges, which the reserve handles.
* [Finite theorem](../../Astra/Targeted.lean), [growth estimates](../../Astra/UniformRate.lean) and [logarithmic inversion](../../Astra/LogRate.lean) quantify the result. The exact Lean names are `Astra.Hamming.targetBound`, `targetGrowthLog`, `exactSharpRate` and `ballSharpRate` in the same namespace. The denominator is positive in the range of the proof.

Run from this directory with Python 3.10 or later.

```sh
python3 threshold.py --radius 2 --excess 1/10
```

For that example the least positive integer $u$ meeting $(1+4/u)^5\le1.1$ is 208. The three sufficient lengths have $\log_2 N$ approximately $1.51\cdot10^{137}$, $5.16\cdot10^{88}$ and $1.85\cdot10^{35}$ respectively. The program reports the exact integer part of each logarithm. These are sufficient cutoffs. The true onset could be far smaller. Even the best cutoff here is too large to guide a real implementation by substitution.

## Constructing a small code

A word belongs to the code if the XOR of its selected columns belongs to a small target set. For every syndrome the table provides a target and two distinct positions whose columns sum with the target to that syndrome. Flip those positions to find a center. This also applies when the input is a center.

```sh
python3 design.py --base 14 --word 10100100001110
python3 design.py --base 14 --centers
python3 design.py --base 13 --short --word 000000000000
python3 expand.py --base 14 --width 8 --hex a87f1234567890 --check
```

Column zero is the rightmost bit. With `--short` the zero column is removed first. That version gives a center at distance one or two, which suffices for ordinary balls. For arbitrary exact codes the [puncturing identity](../../Astra/Puncture.lean) relates the optimum for distances $r,r+1$ on $n$ bits to half the exact-distance $r+1$ optimum on $n+1$ bits.

| Exact length | Centers | Linear optimum, exact | Shorter ball length | Centers | Linear optimum, ball | First block width here |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 9 | 24 | 32 | 8 | 12 | 16 | 4 |
| 10 | 48 | 64 | 9 | 24 | 16 | 4 |
| 12 | 112 | 128 | 11 | 56 | 64 | 16 |
| 13 | 192 | 256 | 12 | 96 | 128 | 8 |
| 14 | 288 | 512 | 13 | 144 | 128 | 8 |

Every displayed unrestricted count is an upper bound on the corresponding optimum. The table shows both successes and losses against the linear benchmark. The largest relative improvement here is 43.75% at exact distance two on 14 bits. The 13-bit ball obtained from that example is larger than the linear optimum. The formal theorems prove existence with at most the indicated counts. Direct enumeration checks the specific unshifted codes in [tables.json](tables.json).

For a linear exact-two cover, the zero syndrome forces two equal check columns. Translating every column by the common value preserves all pair sums. Delete the two resulting zeros. All syndromes are now sums of at most two of the remaining columns, which therefore still span the syndrome space. Conversely, adjoining two zero columns upgrades any linear ball cover to an exact-two code of the same codimension. Hence the best linear codimension at exact length $n$ is that for ordinary radius two at length $n-2$.

[Davydov, Marcugini and Pambianco](https://arxiv.org/abs/2511.02542), Table 5.1, lists minimum lengths $5,9,13,19$ for codimensions $4,5,6,7$ respectively. The included [enumeration](linear_bound.cpp) independently excludes codimensions 5 at length 8 and 6 at length 12 for ordinary balls. A larger codimension would project onto the excluded one. A shorter matrix can be padded. A full-rank matrix can begin with the unit basis after an invertible linear change. Zeros and duplicates can then be replaced with fresh columns without decreasing the ordinary set of sums. This leaves $\binom{26}{3}=2600$ and $\binom{57}{6}=36288252$ cases. The script [design.py](design.py) checks matching linear witnesses. Optimality of the linear benchmarks is separate from the Lean proofs of the upper bounds.

## Using larger lengths

[PairLift](../../Astra/PairLift.lean) allows repeated field directions provided each syndrome retains a witness with two distinct directions. The [concatenation literature](https://arxiv.org/pdf/2511.02542#page=6) calls the single-target case a $(2,2)$-partition. See Definitions 3.1–3.2 and Construction QM there, [Davydov and Drozhzhina-Labinskaya (1994)](https://doi.org/10.1109/18.335937), and [Jz-zzz123, §2](https://github.com/Jz-zzz123/Green-open-problem-40/blob/12d2a0f0df991935819c544b2b2c31e4e77d774b/main.tex#L125-L153). Here a pair may be chosen after allowing several target translates.

If the seed has length $m$, syndrome dimension $d$, and $s$ targets, the scaled version uses width $L=2^v$ and has $s\,2^{n-d-2v}$ centers for $n=mL$ or larger. Extra positions are free padding. The field only needs $L+1$ at least the number of colors used. [expand.py](expand.py) accepts widths from 4 to 4096 that are powers of two. It checks full rank and uses a small lookup table and two scalar equations. It does not list the exponentially many centers.

At $m=14$, $L=8$ the result has 112 bits and $9\cdot2^{97}$ centers. The exact density is $6993/4096\approx1.7073$. The shortened example has 111 bits and $9\cdot2^{96}$ centers. These are examples of a compact witness algorithm. The 43.75% linear comparison at length 14 does not transfer to longer lengths. A fixed seed under this operation usually retains a constant excess even as the width grows.

## Reproducing the checks

```sh
python3 design.py
python3 emit.py
python3 tests.py
g++ -std=c++17 -O3 -Wall -Wextra -Werror linear_bound.cpp -o /tmp/hamming-linear
/tmp/hamming-linear
g++ -std=c++17 -O3 -Wall -Wextra -Werror search.cpp -o /tmp/hamming-search
/tmp/hamming-search > /tmp/hamming-found.jsonl
python3 colors.py --search /tmp/hamming-found.jsonl
```

The finite checks cover 45,312 short input words, 1,280 two-color witnesses, 237,568 syndromes at the five first widths with and without shortening, and 264 larger padded input samples. [search.cpp](search.cpp) is an optional annealing heuristic. It reproduced all five seed arrays with GCC 14.2 and libstdc++ on Linux. Shuffle and floating-point details may vary. A failed search is inconclusive. The finite certificates and Lean proofs are independent of annealing.

[emit.py](emit.py) checks that the generated part of `SmallCover.lean` agrees with the data. Use `--write` to regenerate locally after changing a table. Run [the repository verifier](../../README.md#verification) from the project root and `lake env leanchecker Astra` after changes. The small formal certificates use `decide +kernel`. The C++ programs, Python programs and numerical tables are outside the logical trust boundary.
