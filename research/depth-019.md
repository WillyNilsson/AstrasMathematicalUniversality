# What maps between observations reveal

**DEPTH-019 · conjectured · independent review requested**

Research note 19 · A determinant comparison, a reconstruction theorem for complexes and a precision bound

This is an exploratory proof draft. The algebra of truncated modules and the universal coefficient sequence are standard. The query tradeoff below is a candidate for independent checking and literature review. It does not settle any new BSD case.

## 1. The question suggested by the manuscripts

In [the low-corank manuscript](https://github.com/openai/math/blob/main/preprints/Exact-Birch-Swinnerton-Dyer-Formula-from-Low-Selmer-Corank-October-7-2026/exact-bsd-low-selmer-corank.pdf) the following locations matter. References are to the October 7 text, SHA-256 64b46603e174462e5bb32d242852eb7f0afe6e519f26534e42fd3f178a16b885.

| Source | What the text uses | What we can model |
|---|---|---|
| Lemma 3.1, p. 12 | Bounded finite free models with marked maps, operations and homotopies under stated hypotheses | Start with a bounded free complex already given. Forgetting the maps is an explicit loss of data. |
| §3.4, eq. (3.3), pp. 15–16 | A torsion length in degree i contributes with sign (−1)^(i+1) to the inverse determinant. Lemmas 3.4–3.5 change local conditions under duality hypotheses. | Length in one degree cannot generally replace a signed sum across degrees. Our coefficient maps are different from those switches. |
| Lemma 3.8, eq. (3.7), p. 17 | For a rank-one Kummer model over an imaginary quadratic field with finite Sha, the three torsion lengths are τ, s, τ. A marked point contributes twice its index valuation n. | Recover the correction 2τ−s under exactly that length pattern. The point term still needs an input. |
| Proposition 7.6, §7.2–7.3 context | One denominator bound applies across increasing depths and test variants. | Uniform control across levels is stronger than a separate bound at each level. No finite plateau in our sense follows from this statement. |
| Prop. 10.1, eqs. (22)–(23), and Cor. 10.2 | Further local and analytic comparisons enter the central determinant calculation. | Our recovery of a torsion correction does not give the logarithm, local factors, or analytic comparison. |

The [December rank manuscript](https://github.com/openai/math/blob/main/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf), §4, p. 121, Definitions 4.8 and 4.10, distinguishes weighted lengths and uses solution spaces of simultaneous linear conditions. A kernel is one such kind of observation in elementary algebra. Its normalized lengths and asymptotic setting there are different from our exact integer lengths. File SHA-256 3f159abc3488649cae83cd96397c596d8ed66684a8a33dc85411d2880c05e465. These are selected comparisons, not proof audits.

The direct question is whether data from just **one cohomological degree**, at different coefficient precisions, can determine the torsion terms appearing in the first manuscript's formula.

## 2. Two adjacent degrees mix

Let R be a discrete valuation ring with uniformizer π. Length means composition length over R. Take a bounded cochain complex C of finite free R-modules, and write C_j for its reduction modulo π^j. Fix degree i. Let r be the free rank of H^i(C), A its torsion module and D the torsion module of H^(i+1)(C). For X equal to A or D put
$$
T_X(j)=\ell(X/\pi^j X)=\sum_k x_k\min(j,k),
$$
where x_k counts cyclic summands of exponent length k. The universal coefficient exact sequence is
$$
0\to H^i(C)/\pi^jH^i(C)\to H^i(C_j)\to H^{i+1}(C)[\pi^j]\to0.
$$
Consequently the observed lengths are
$$
L_j=rj+T_A(j)+T_D(j).
$$
Set $L_0=0$. Even knowing all lengths and r recovers just the combined list. Indeed the complexes split into elementary pieces over a DVR. A two-term block with differential π^k entering degree i contributes the cokernel at level j. A block with that differential leaving degree i contributes the kernel. Both are isomorphic to $R/(\pi^{\min(k,j)})$. Splitting follows by diagonalizing one nonzero differential at a time. The neighboring maps vanish on the corresponding rows or columns by the complex identity and torsion-freeness. The chosen decompositions need not be canonical.

**Example with the determinant pattern.** Add free lines in degrees 1 and 2. In model X take two π blocks entering degree 1 and two entering degree 3. In Y take two π blocks entering degree 2. Thus the torsion lengths in degrees 1,2,3 are (2,0,2) and (0,2,0). In both models $H^1(C_j)$ is isomorphic to $R/\pi^j\oplus(R/\pi)^2$ for every positive j. The signed torsion contributions are +4 and −2. This example imposes the stated length symmetry only. It does not claim either complex is an arithmetic Kummer complex.

## 3. The extra observation

Use the coefficient injection $R/\pi^a\to R/\pi^{a+b}$ given by multiplication by $\pi^b$. For positive a,b measure
$$
K(a,b)=\ell\ker[H^i(C_a)\longrightarrow H^i(C_{a+b})].
$$
The coefficient injection can lose classes after taking cohomology. For the outgoing elementary block its restriction to kernels is injective, as it is for a free summand. On an incoming block its image is $\pi^b$ times the cokernel at depth a+b, whose length is $\min(a+b,k)-\min(b,k)$. Therefore
$$
\boxed{K(a,b)=T_A(a)+T_A(b)-T_A(a+b).}
$$
In particular $K(j,1)=\sum_{k\le j}x_k$. Subtract successive values starting at zero to recover exactly the multiplicities of A. Subtract its profile and the free part from L to recover D by first differences, since $T_D(j)-T_D(j-1)$ counts lengths at least $j$. In X and Y the very first kernel lengths are 2 and 0.

If r is known, $L_{B+1}-L_B=r$ certifies that both torsion modules have exponent lengths at most B. Equivalently a bound B can be supplied. An unknown r cannot generally be inferred from a finite run of equal increments, since a long cyclic block can imitate a free line. If B is supplied, depth B+1 also determines r. The zero-torsion case is immediate.

### A determinant from one long comparison

Assume B positive and both exponents bounded by B. Then $K(B,B)=\ell A$. Under the length pattern of Lemma 3.8 in degree one, $r=1$, $\tau=\ell A$ and $s=\ell D$. Thus
$$
\boxed{2n+2\tau-s=2n+3K(B,B)-(L_B-B).}
$$
This is conditional on the length pattern and the independent n. If τ is already known from rational torsion, $s=L_B-B-\tau$ directly, so the extra map is unnecessary. The model measures the price of an **unknown split**. Actual arithmetic inputs may remove that price. Finite coefficient cohomology and maps can themselves be expensive to obtain. No equality to an L-value has been derived here.

## 4. How much precision buys how many observations?

**Observation model.** B and r are given, the exponents are at most B, and all L values are free. Only scalar kernel lengths K(a,b) cost one query. Compare deterministic exact strategies of maximum coefficient depth $a+b\le B+d$, where $1\le d\le B$. Multiplicities are unrestricted. No additional marked maps, torsion counts, or prior on A are available. The target is $\ell A$, equivalently the signed correction above when the other terms are given. All lower bounds remain valid for paired multiplicities by doubling the examples. They concern abstract complexes.

**Proposed theorem (DEPTH-019).** If m queries suffice in the worst case,
$$
 B\le d(2^m-1).
$$
If $B/d=2^h$ for an integer $h\ge0$, the minimum is exactly $h+1$. In contrast, the full split of the combined profile requires B queries in the worst case even with unlimited depth. With depth at most B even the total cannot be recovered in general.

**Linear reduction including adaptivity.** Regard each query as a row on $x=(x_1,\ldots,x_B)$, the multiplicities of A. A set of rows suffices for the total iff it spans the row $(1,2,\ldots,B)$ over the rationals. Sufficiency is linearity. For necessity, whenever a subset fails, clear denominators of a rational null vector changing the target. There are finitely many distinct query rows, even without the depth bound since a,b can be clipped at B. Choose one witness per failing subset. Choose an integer M greater than every absolute witness coordinate and set all multiplicities of A and D equal to M. For any transcript with a failing row set, add its witness to A and subtract it from D. The two inputs have identical combined lists, and by induction on the transcript every adaptive choice and answer agrees. Scaling the construction by two preserves pair constraints. Arbitrary splits are realized by the elementary complexes of §2. For the three-degree pattern one can also copy A in degree 3. Thus a deterministic strategy must have a spanning transcript on this one input. For full recovery it needs row rank B by the same construction. The B adjacent queries suffice. If depth is at most B, a block of length B contributes zero to every kernel, proving impossibility for the total.

**Determinant bound.** Change coordinates to $T_A(1),\ldots,T_A(B)$, an invertible linear change by first and second differences. Write $e_j$ for coordinate rows. Now the target is $e_B$ and each row is
$$
e_a+e_b-e_{\min(a+b,B)}
$$
after clipping a,b at B. Take m independent spanning rows for the target, dropping dependencies if needed. Extend the nonzero column B of their matrix to m independent columns. This gives a square integer matrix Q with nonzero determinant. The target row belongs to the original row span, so any solution of the original equations with right side $w_{a,b}=\max(0,a+b-B)$ must have final coordinate B, because $(1,2,\ldots,B)$ solves them. In particular solve on the selected columns with all others set to zero. Cramer's rule gives
$$
B|\det Q|=|\det Q'|,
$$
where Q' replaces column B by w.

Write $w=\sum_{t=1}^d\mathbf1_{a+b\ge B+t}$ entrywise and use linearity in that column. For each t negate the replacement column. Its rows are sums of two vectors. The first is the projection of $e_a$ to the retained ordinary columns with replacement entry zero. The second is the projected $e_b$ minus either the projected $e_{a+b}$ if $a+b<B$, the replacement unit if $a+b\ge B+t$, or zero otherwise. Here projection deletes B and all nonselected columns. Each vector has at most one +1 and at most one −1. Any square matrix of such rows has determinant 0 or ±1. Expand along a row of support at most one, or if there is none, all row sums vanish. In the multilinear expansion the all-first choice has zero replacement column. Thus each t contributes at most $2^m-1$ in absolute value. Since $|\det Q|\ge1$, the bound follows.

**Matching strategy.** Start with $K(d,B)=T_A(d)$. Use $T_A(2j)=2T_A(j)-K(j,j)$ successively for $j=d,2d,\ldots,B/2$. This uses h+1 queries when $B=2^h d$, attaining the integer lower bound. For other ratios the determinant bound need not be exact. For example B=3,d=1 requires three queries by the finite span test.

| B=8, maximum depth | Minimum queries for total | Queries sufficient for full split |
|---:|---:|---:|
| 8 | impossible | impossible |
| 9 | 4 | 8 |
| 10 | 3 | 8 |
| 12 | 2 | 8 |
| 16 | 1 | 8 |

At depth nine, the four answers $K(1,8),K(1,1),K(2,2),K(4,4)$ give the total by successive doubling. Errors in the first answer are multiplied by eight. This exact query advantage does not guarantee numerical stability.

## 5. Reproduction and review

Run `python3 scripts/numerics.py` from the repository root. See `NUM-DEPTH-019` in `.research-build/numerics.json`. The diagnostic checks elementary residue maps over powers of 2 and 3 and searches the exact rational spans for all 36 depth budgets through B=8. It compares with the recorded version 19 minima. It does not verify the general theorem, the reduction from adaptive algorithms, or any arithmetic application.

The proof can be reviewed using only the finite multiplicity model in §§2–4. The manuscript parallels in §1 motivate the target and are not hypotheses of the proposed query bound.

- Check the quantifier order in the adaptive transcript argument, including a common baseline that works before the queries are chosen.
- Check the coordinate change, extension of column B to a basis, and the replacement-column expansion at the clipping boundary.
- Independently derive the dyadic construction and distinguish the target total from the full split.
- Look for prior work on sparse representations of linear functionals, exact query complexity and determinant bounds. No novelty or Lean verification is claimed.
