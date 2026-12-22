# V88 · Checks on the positive mixtures

[The question](positive.md) · [Two points](mirror.md) · [Many points](rayprefix.md) · [Build guide](lean/README.md)

## 1 · Scope of the proofs

* [DivisionRolle](lean/V88/DivisionRolle.lean) and [PositiveRays](lean/V88/PositiveRays.lean) prove the bound on total multiplicity on the closed interval for a finite set of distinct $x>-1$, with arbitrary nonzero real weights and at most $m+1$ points. The numerator after differentiation has one fewer summand. A root at an endpoint is counted.
* [RayMoments](lean/V88/RayMoments.lean) and [RayChannel](lean/V88/RayChannel.lean) prove the initial vanishing implication via polynomials of exact degree $s$, including the three explicit normalized binomial readings. `V88.Mixture.prefixes` proves the sum bound. The change of variables from the signed arrays, the identification with eigenvalues, rational kernel existence and the sign alternation use hand arguments.
* [BinomialRatio](lean/V88/BinomialRatio.lean) proves strict increase of $H_s(u)/H_s(v)$ for $0<v<u<1$. [LossGroups](lean/V88/LossGroups.lean) proves the elementary field separation, the logarithmic bounds, the sum exchange, the simultaneous loss estimate and the identity when at most one group vanishes per prime.
* The claims about [modular bases](cutprime.md), content, construction of weights, limit estimates and the resulting failure of any uniform additive constant are hand proofs for review.

## 2 · Reproduction

Run `python3 -B diagnostics/mix88.py` for 1,470 checks. Add `--all-pairs` for 5,736. [Source](../../diagnostics/mix88.py). No random inputs or floating-point assertions.

* Use $2\le m\le9$ or 24, and sets of $3,m+1,\max(3,\lfloor m/2\rfloor+1)$ distinct triples, deleting duplicate sizes. Enumerate in increasing $c$ then $a$, then sort by $b/a$. Compare direct polynomial expansions with the homogeneous three-term recurrence. For all splits of length $k$ through $m=8$ or 16 check the determinants exactly. For a balanced split of $k-1$ compute the signed kernel minors and check the first nonzero indices and multiplicities at all three locations.
* Choose a power of two large enough for positivity and full rank. Check the content and the remaining dimensions at the primes from 13 to 41 when the fixed divisors are absent. Test the reflected pair separately at exponents $1,5,9,20,40,100$, including collisions at the primes from 5 through 41. The checks on the readings need no assumptions on a modular eigenbasis.
* Compare to balanced blocks using [the direct determinant and rank checks](pairedchecks.md) through $m=3$ for the largest point sets and through $m=3$ or 4 for the reflection. At $m=2$ additionally regroup the original arrays at exponents 1 and 5, directly checking all primes through 19. The four expected [small-characteristic discrepancies](cutprime.md) must occur with their precise ranks.

The printed thresholds use floating point for illustration. Four strict comparisons are checked by rational arithmetic. For [the two-point threshold](mirror.md) use
$$
 \log N\ge\lfloor\log_2N\rfloor\log 2,\qquad
 \log2>842/1215,\qquad
 \eta_m\le1+\sum_s\left(\frac{w_s^2}{2}+\frac{w_s^3}{3(1-w_*)}\right).
$$
The second bound takes the first three terms of $2\operatorname{arctanh}(1/3)$ and the third bounds the logarithm series from degree three onward by a geometric series. The strict thresholds exceed $11/10,6/5,13/10$ at $m=16,32,128$ respectively. For [the large family](positive.md) with $m=64,k=65$, the weaker $\log2>2/3$ already gives a threshold above $900000$.

## 3 · Handoff

Check that the exponent of $M$ in the homogeneous eigenvalue is $m-s$ before normalizing, that both weights in the reflection have bounded common factors and that the exceptional primes are fixed **before** the growing parameter. An independent next question is whether $2\log 2$ is the sharp limiting factor for this reflected pair. A matching lower bound on prime losses would require controlling the radicals of many fixed linear forms on the pair of weights. Any use of abc for this step must be reported as input.
