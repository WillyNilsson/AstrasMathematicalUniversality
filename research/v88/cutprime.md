# V88 · The basis works at every prime above the number of colors

[Diagonalization](threespectra.md) · [Uses](positive.md) · [Small-prime checks](mixchecks.md)

The [earlier proof](threespectra.md) allows an unspecified finite set of exceptional primes. In fact for integral tables every $p>2m$ works. No prime must be excluded merely because two eigenvalues coincide. This statement concerns the common basis, independently of primes in the content of a particular parametrization.

## 1 · A basis which can be reduced

In a block with $n=2l$ single colors take the level $j$ vector $v$ given by a product of differences on $j$ disjoint pairs, with chosen right endpoints as in the earlier proof. Its coefficients are indexed by $j$-subsets. It satisfies $Dv=0$ for the down operator. Indeed summing the coefficients over one missing choice gives opposite contributions. The vectors at a fixed $j$ are independent even over the residue field by their distinct leading terms, with leading coefficients one.

The up operator $U$ takes a subset to the sum of its one-element extensions. On level $i$ we have $DU-UD=(n-2i)I$ by counting. Consequently for $r\ge1$
$$
 D U^r v = r(n-2j-r+1)U^{r-1}v .
$$
For $1\le r\le l-j$ both factors are positive integers at most $n$. Thus $D^{l-j} U^{l-j}v$ is a nonzero scalar times $v$ in characteristic zero and in every characteristic $p>n$. Applying one further down operator gives zero when the level permits it.

In any dependence of the vectors $U^{l-j}v$ take the least $j$ occurring. Applying $D^{l-j}$ kills all terms with greater $j$ and isolates this independent family. That proves independence of the whole list. The total dimension is $\binom{2l}l$. Up to the factor $(l-j)!$, invertible in these characteristics, the resulting vectors are exactly the alternating-pair eigenvectors. Taking all blocks proves the claim. In particular with integral coordinates in the monomial table, the rank is the sum of $N_s$ over nonzero readings even when eigenvalues collide.

## 2 · Two small primes that cannot be handled by the same rule

At $m=2$, the third cut of $3T_2(1,2)+T_2(2,1)$ has eigenvalues $36,6,-12$ in the fixed frames. All are divisible by 2 and by 3. The actual ranks are **15 modulo 2** and **one modulo 3**.

* At 3 only the second summand survives. Its mark is 3 and the rank is one by [the second divisor](markrank.md).
* At 2 the two summands reduce to the two boundary points with one of $a,b$ zero. In the third cut they are the two other exterior pairings. Up to signed row and column permutations the sum is $I+\mathrm{Swap}$ as in [the boundary computation](pairfail.md). Diagonal basis elements are killed and each unordered pair of different basis elements contributes rank one. There are $\binom62=15$ such pairs.

In particular, reducing a list of characteristic-zero eigenvalues alone can predict rank zero for a primitive matrix. The fixed-length estimates can simply include the primes at most $2m$ in the bounded term.
