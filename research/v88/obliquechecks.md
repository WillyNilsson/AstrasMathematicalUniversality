# V88 · Checks and proof boundary for the oblique bound

[Statement and geometry](oblique.md) · [Word proof](tower.md) · [Lean conclusion](lean/V88/TowerBound.lean) · [Reproduction](lean/README.md)

## 1 · A second construction without a basis of words

The Lean modules work over $\mathbb Q$. At a given step keep two adjacent vertical spaces $U,W$ and maps $c_i:U\to W$ which append the letter $i$. Initially $U=\mathbb Q$, $W=\mathbb Q^d$, and $c_i$ is insertion into the $i$th coordinate. Define
$$
 J(x)=(c_i x)_i,\qquad W' = W^d/J(U)
$$
and let $c'_j$ insert into the $j$th coordinate and take the quotient. If every $c_i$ is injective, so is $J$. Each $c'_j$ is injective too. For a vector concentrated in coordinate $j$ to be $J(x)$, any $i\ne j$ must have $c_i x=0$. Hence $x=0$. This proof works for every $d\ge2$ and gives $\dim U+\dim W'=d\dim W$ at each step. The identification with the word quotient in [tower §2](tower.md) follows by first imposing the old relations and then the last one.

For a pair of successive induced horizontal gates $P,S$ on $U,W$, keep the identity
$$
 S_{ij}c_t(x)=\sum_{h,l} A_{(h,l),(j,t)}\,c_l(P_{ih}x)
$$
where $A$ is the last original gate. Appending $B$ with $\sum_{h,t} A_{(i,l),(h,t)} B_{(h,s),(j,t)}=\delta_{ij}\delta_{ls}$ forces
$$
 (S\star B)_{ij} J(x)=J(P_{ij}x).
$$
The quotient gate satisfies the same first identity with $B$ in place of $A$ and $c'_t$ in place of $c_t$. Full horizontal-vertical surjectivity propagates through composition and then through the quotient. This gives a **single sequence** with the common relation, chosen before any direction or placement.

[Normalize](lean/V88/Normalize.lean) constructs the successive rational matrices. If $A_n$ are the integral adjugate iterates viewed over the rationals, put $s_0=1$, $s_{n+1}=1/(s_n\det A_n)$. The right inverse of $s_n A_n$ is $s_{n+1}\operatorname{adj}A_n$. The determinant never vanishes by reduction. The implementation uses **zero** for the input index, corresponding to $T_1$ in the notes. The dimensions start at $r_0=1$ in both.

## 2 · The conditional Lean conclusion

`V88.Dual.square_lower` takes an integral array with identity reduction into a nonzero commutative ring, the two cardinalities, the lengths and orthogonality of the two differences, and `V88.Dual.tests`. This last hypothesis asks for [five tests](lean/V88/Angles.lean) for each allowed sequence and direction. For the hand realization let $F(m,R)$ be the preflat on $S_m$ at $a,a',-Rv,Rv$, for **all real** $R$. Write $C_m(R)=F(m,R)-2R\log r_m$ and $\tau(x,y)=\|Rv-x\|+\|-Rv-y\|-2R$.

1. $F(0,R)=\|X\|$ by the horizontal wire.
2. $C_m$ is nonincreasing by movement, also across zero.
3. $C_m(R)\ge-(\log q)\tau(a,a')$ for positive $R$ by the full matrix cut.
4. $C_1(R)\le F(T)+(\log d)\tau(b',b)$ by moving the original vertical sites.
5. For each fixed $m$ and all large $R$ the following holds for all $0\le k\le n$.
$$
 kF(m,R)+(n-k)F(m+2,R)+2R\log\binom nk
 \ \le\ n\big(F(m+1,R)+2R\log d+\epsilon(R)\big).
$$
Indeed use [transverse §§2–3](transverse.md) on $S_{m+1}\star T_{m+2}$, taking natural log units. The extra gate costs $\tau(a',a')\log d$ above its vertical budget. Copying the common word twice costs at most $(\tau(a,a)+\tau(a',a'))\log\binom nk$. As $\binom nk\le2^n$, one can take
$$
 \epsilon(R)=\tau(a',a')\log d+(\tau(a,a)+\tau(a',a'))\log 2.
$$
It tends to zero for each fixed unit direction.

The deduction of these tests from the preflat axioms, including the interpolation and word-copying operations, remains a **hand proof**. The hypothesis only specifies prices satisfying the displayed real inequalities with the constructed dimensions. It has no field naming the action of an abstract preflat. Lean proves the algebra of the gates separately and takes the tests as input to the estimate. It then supplies the limits, the recurrence argument and optimization over directions. The elementary finite-depth variant in [oblique §4](oblique.md) is a hand argument.

## 3 · Exact controls

Run `python3 -B diagnostics/oblique88.py --all-pairs` from the repository root. The [standard library script](../../diagnostics/oblique88.py) reports 15,487 cases with no tolerance.

* 14,676 words compare first and last reductions for $d=2,3,4,5$ through lengths $10,7,6,5$ respectively. Dimensions are checked at each length.
* 780 dimension and recurrence checks cover every $d=2,\ldots,21$ and depth $2,\ldots,40$. They include the equality example truncated at that depth and the coefficients for a defect at every interior position.
* 30 integral matrix sequences test every horizontal entry of the relation subspace and the quotient with $q=2$, $d=2,3$, depths $6,4$ respectively, and primes $2,3,5$. Five input matrices for each pair use seed 88032. Adjugate determinants are retained in the lower block.
* A diagonal gate distinguishes the correct vector from a wrong pairing.

The routine diagnostic uses a 301-case subset of parameter ranges. No computation evaluates an unknown preflat or distinguishes its price from the modular value.
