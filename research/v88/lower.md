# V88 · What the square test forces below one given geometry

[Proof](lowerproof.md) · [Keeping specified values](lowermarks.md) · [Lean, controls and handoff](lowerchecks.md)

**Claim for review.** On rational tensors, the square lemma with real error for a given flat $F$ characterizes the existence of **one modular flat below $F$ on every tensor at once**. For a minimal geometric flat this gives modularity of $F$ itself. For a general flat the conclusion allows strict decrease. The abstract selection step is checked in Lean. The application to flats is a hand argument with the external inputs specified below.

This addresses part of [Eto v2, Remark 8.6(c,d)][eto]. The hand proof of the direction from the square test to modularity below $F$ uses the semiring rules, ordinary geometric results and compactness. The reverse uses [Alpöge's square lemma as stated in Eto, Theorem 5.11][alp]. No claim about priority or the status of the underlying manuscripts is intended.

## 1 · Statement

Use [Eto Definition 3.1][flat] including the sum law, over $\mathbb Q$. Place tensors anywhere in the Euclidean plane. Work on nonzero tensors with natural logarithms and the trivial scalar absolute value. The order $G\le F$ means simultaneous comparison on **all** tensors at **all** placements. Values of zero are restored by the respective conventions. Homogeneity of $F$ is unnecessary.

Write $D_R(q)$ for the product of two independent $q$-letter equality wires on the diameters between $-Re_i$ and $Re_i$ for $i=1,2$. Write $D=D_1(2)$, so $D^n=D_1(2^n)$ up to relabelling and $F(D)=4\log 2$. All powers and products here are tensor products, with factors at a common site grouped. Let $\preceq_M$ be [OpenAI ATG Definition 5.1][atg], the asymptotic comparison allowing both a high integral error and a small real error. On integral representatives use [Eto Theorem 4.3, Definition 4.4 and Corollary 4.5][mod] to identify modularity with monotonicity for this relation.

**The following conditions are equivalent.**

1. **(Err)** in [Eto §8.2][err]. For all $k\in\mathbb R$, $\epsilon>0$ and all sufficiently large $q$, if $D_1(q)/2=Y+Z+L$ with $Y$ rational, $\|Y\|_\infty\le q^k$, $Z$ integral and $\|L\|_\infty\le q^{-6}$, then $F(Y)\ge(4-\epsilon)\log q$.
2. **Sparse binary test.** For every integer $B\ge1$ and $\epsilon>0$, there are arbitrarily large positive $n$ such that **every** dyadic $A$ of entry height at most $Bn$ with
   $$
   D^n=A+2^{6n}Z+E,\qquad Z\text{ integral},\quad \|E\|_\infty\le 2^{-6n}
   $$
   satisfies $F(A)\ge (4-\epsilon)n\log 2$. Height bounds both absolute value and reduced denominator by $2^{Bn}$. The good lengths may depend on $B,\epsilon$.
3. **No cheaper supply for a power of the crossing.** On each finite site set $S$ containing the four sites, for every integer $a\ge1$ and nonzero integral tensor $V$ there,
   $$
   D^a\preceq_M V \quad\Longrightarrow\quad F(V)\ge 4a\log 2.
   \tag{1}
   $$
   The demand has a one-letter alphabet at every extra site. The supply is unrestricted in its alphabets and may use those sites.
4. **One lower modular flat.** There exists a modular flat $G\le F$. One may require $G$ homogeneous and minimal among modular flats on this plane.

Indeed $1\Rightarrow2$ uses $Y=A/2$. Condition 4 gives 1 by the cited square lemma for $G$ and dominance. It gives 3 by monotonicity. The [proof](lowerproof.md) supplies $2\Rightarrow3\Rightarrow4$. A violation of (1) is finite data $S,a,V$ **with an asymptotic premise**. It is not a finite-time decision procedure for the preorder. The proof gives failures of the binary test at every sufficiently large length if (1) fails.

## 2 · What transfers between the two approaches

Under the [finite-site correspondence](modular.md), [its whole-plane version](blocks.md) and [the calibration](cold.md), a modular flat on $\mathbb Q$ gives a curved geodesic functional of the pinned AAC library on $\mathcal O_{\mathbb Q}$, in the coordinates inverse to $C(x_0,x_1)=(x_0/\sqrt2,x_1)$. Here the induced AAC norm is $\sqrt{2x_0^2+x_1^2}$. The whole-plane correspondence in §5 of [blocks](blocks.md) is order preserving. It suffices to use the unblocked equivalence in [modular](modular.md) when blocked comparison is not needed.

Apply [`V88.Radial.minorant`](lean/V88/Minorant.lean) to that particular functional. In the calibrated coordinates the resulting **single** lower choice $H\le G\le F$ is homogeneous and modular, minimal among modular flats, satisfies the AAC library's `ObeysLiouville`, passes [the ground-ring tests](groundtests.md), and yields an actual OpenAI `ColdPrice` with the same global values after clearing denominators. These last formal implications start from the AAC functional. The identification of the hand-constructed $G$ with such a functional is by hand.

For comparison with the **estimates**, the [minimal-witness argument](blocks.md) using the proof of OpenAI's adelic comparison and the [field extension argument](arithmetic.md) apply to this same $H$. Conditional on those cited inputs one gets an extension retaining these values and the simultaneous adelic inequality, hence the finite-place Frobenius estimate. The [rational comparison](comparison.md) gives the single-functional Liouville estimates in Eto's conventions, with the dependencies there. In reverse it even suffices to find any flat $H\le F$ satisfying the rational $\ell_1$ estimate at 2 alone, by [the two-error argument](carries.md). A `ColdPrice` by itself asserts none of those estimates. A single nontrivial local valuation is also different from the trivial absolute value on the global ground ring.

Consequently, subject to the indicated arithmetic inputs, (Err) for $F$ detects the possibility of choosing **one common arithmetic witness below it**. It does not identify independent choices in two proofs.

## 3 · Why minimality matters

* If $F$ is minimal among all geometric flats, $G\le F$ already implies $G=F$. If $F$ is homogeneous and minimal among homogeneous geometric flats, use the homogeneous lower choice. Thus on either minimal class (Err) gives (Mod) for the very same $F$ and, with §2's inputs, the arithmetic estimates there.
* For every flat, (Err) is the upward closure of modularity within the class of flats. Hence the unrestricted implication (Err) $\Rightarrow$ (Mod) is **equivalent** to upward closure of modularity. The proof does not establish that closure. Minimality inside an arbitrarily chosen family does not give the needed comparison unless the lower choice belongs to the family.
* Likewise (Err) for every flat is equivalent to modularity for every minimal geometric flat. Each flat dominates a minimal one by compactness, closed order and the chain argument on the lower interval. The same holds for homogeneous flats, and each flat dominates its homogeneous dilation limit by [Eto Theorem A.11(b)][convex].
* For a specified $F$ and specified data, [the marked test](lowermarks.md) computes precisely what can be retained by a modular choice. The further descent from a modular choice to a minimal one need not preserve extra readings. We do not infer arithmetic estimates for an arbitrary nonminimal modular flat.

[eto]: https://hexagonmath.org/pdf/2612.04265v2#page=40
[alp]: https://hexagonmath.org/pdf/2612.04265v2#page=24
[flat]: https://hexagonmath.org/pdf/2612.04265v2#page=8
[err]: https://hexagonmath.org/pdf/2612.04265v2#page=38
[mod]: https://hexagonmath.org/pdf/2612.04265v2#page=16
[atg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=12
[convex]: https://hexagonmath.org/pdf/2612.04265v2
