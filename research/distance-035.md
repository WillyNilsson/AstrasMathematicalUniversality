# Version 35 · Exact damage thresholds, calibrated pairing measurements and complexes

Draft for independent review. This develops [v34](https://github.com/WillyNilsson/AstrasMathematicalUniversality/pull/18). It does not claim novelty or formal verification. The results concern abstract measurement models. The stronger measurements in §2 require extra access.

## 1. DISTANCE-035 · Optimal recovery from unlabelled readings at each depth

Let G be a finite abelian p-group with perfect symmetric or alternating pairing into $\mathbb Q/\mathbb Z$. Fix the pairing category, prime p and dimension $d=\dim G[p]$. The observer knows $h_0=\log_p|G|$. Write $h_t=\log_p|p^tG|$, $V_t=G[p]\cap p^tG$ and $N(r)=(p^r-1)/(p-1)$. A list of lengths records cyclic summands of orders $p^a$, with $a^k$ in a list meaning k copies of length a.

At each depth $t\ge0$ observe the multiset of v34 readings $y_t=h_{t+1}(H)$ for all $N(d)$ line kernels, once each. No matching across depths is supplied. Up to s entries may be erased and up to b surviving entries replaced arbitrarily per depth. Damage can move. We seek the group type uniformly over all sizes, comparing only groups of equal size and dimension.

**Claim.** Exact recovery in this model is guaranteed precisely for $2b+s<D$, where

| Category | Range | D |
|---|---|---|
| Symmetric | $d\ge2$ | $p^{d-1}$ |
| Alternating | even $d\ge4$ | $p^{d-2}(p+1)$ |

In the remaining possible dimensions the known size already fixes the group type. These thresholds need not be optimal at a particular size or when observations retain their labels or whole histories.

### Reading rule and sufficiency

A line of height a has first nonzero projection in length a, equivalently it is in $V_{a-1}$ but outside $V_a$. The v34 formula is

$$y_t=h_t-2\mathbf1_{t<a}+\epsilon\mathbf1_{t=a-1}.$$

Here $\epsilon$ is one if the length-a projection has nonzero self-pairing in the residue form and zero otherwise. For standard orthogonal blocks with matrix $A/p^a$ this tests $u^TAu\ne0$ modulo p on that block. It is zero in the alternating case. For a proof, the image of the adjoint is the orthogonal complement of the kernel line. At depth t the index loss is one logarithmic unit when the line lies in $V_t$, zero otherwise. A second unit is lost exactly when a lift by $p^t$ of its generator pairs trivially with the line. This holds automatically before the final lift. Section 2 gives the general counting argument and realizes the probes.

When $h_t>h_{t-1}-d$ for positive t, some length is less than t. Hence $V_t$ has codimension at least one, or at least two for alternating forms since lengths occur in pairs. Thus at least D readings equal $h_t$. No correct reading exceeds it. With $2b+s<D$ the $(b+1)$-st largest surviving value, maximized with $h_{t-1}-d$, gives $h_t$ by induction. Stop at zero. Second differences recover multiplicities.

### Necessity by explicit pairs

Two columns of size $N(d)$ have replacement distance $N(d)$ minus their multiset overlap (sum of minimum multiplicities). At distance $r\le2b+s$ erase up to s unmatched entries on both sides, then split the remaining disagreements between sides, changing at most b on each. Doing this independently at each depth gives identical damaged data. It therefore suffices to find two types with at least $N(d)-D$ common entries in every column. Pairings below use orthogonal blocks, each divided by p to the power of its length. Unary and diagonal blocks have numerator one on the diagonal.

**Alternating.** Take $(1^2,3^{d-2})$ and $(2^4,3^{d-4})$ with standard alternating planes. Their sizes agree. At depth zero all readings coincide. At depth one the first group's $N(d-2)$ long lines agree with every reading of the second. At depth two the first profile exceeds the second by two. Its $N(d-2)$ long lines lose two and match the second group's $N(d)-N(d-4)$ lines losing zero. Later profiles vanish.

**Symmetric, dimension two.** For $(1,4)$ and $(2,3)$ use diagonal forms. The long line in each gives the same tail $(3,1,0,\ldots)$, sufficient for overlap one.

**Symmetric, odd p and $d\ge3$.** Take
$$A=(1,3^2,4^{d-3}),\qquad B=(2^2,3,4^{d-3}).$$
Use an anisotropic length-three binary block on A (diagonal $1,-u$ for a nonsquare u) and a hyperbolic length-two block on B (off-diagonal ones, diagonal zeros). Use identical diagonal length-four blocks. The required overlap is $N(d-1)$.

* Depth zero has that overlap from the lines of A missing length one, since every B line loses two.
* At depth one those same A lines lose two. In B at least $2p^{d-2}+N(d-2)$ lines lose two by the two isotropic directions in the binary block and the lines missing it.
* At depth two $h_2(A)=h_2(B)+1$. The $(p+1)p^{d-3}$ lines of A first active at length three lose one and can be matched to the $(p+1)p^{d-2}$ lines of B first active at length two losing zero. The remaining $N(d-3)$ deep lines of A lose two and match among the $p^{d-3}$ lines of B first active at length three losing one. The two matches total $N(d-1)$.
* From depth three the histograms coincide because only the identical length-four blocks can cause loss.

**Symmetric, $p=2$ and $d\ge3$.** Take
$$A=(1,4^2,5^{d-3}),\qquad B=(3^3,5^{d-3}).$$
Use the symmetric off-diagonal unit matrix on the length-four block of A and diagonal forms elsewhere. The two profiles differ by one at depth two and two at depth three, with A larger. At depths zero and one the $N(d-1)$ lines of A missing length one match B readings losing two. At depth two these lines lose two and match B readings losing one. There are $2^{d-1}$ such B readings because odd parity of the first three coordinates is one affine condition. At depth three those A lines still lose two since the binary block has zero self-pairing modulo two. They match B lines losing zero, of which there are $N(d)-N(d-3)$. From depth four the histograms agree. This finishes the sharpness argument.

## 2. CALIBRATE-035 · Recovering a labelled pairing with reference summands

Ordinary radical sizes cannot distinguish a pairing from a unit multiple. For instance on $C_3$ the coefficients $1/3$ and $2/3$ are nonisometric and have the same radical sizes on every subgroup. We now allow a known orthogonal reference summand, specified elements of G, and arbitrary subgroup kernels. Assume the exponent divides $n=p^m$ and the group size is known.

**Measurement lemma.** For a paired source S and any $K\le S$ one can construct a perfectly paired H and adjoint maps $F:S\to H$, $B:H\to S$ with kernel K for F and both composites n. Then

$$|nH|=|S|/(|K|\,|\operatorname{rad}(K)|).$$

Indeed $BH=K^\perp$ by finite duality and $nH=F(K^\perp)$. Its kernel on that subgroup is the restricted radical. More generally the same count at depth t replaces S in the numerator by $p^tS$ and K by $K\cap p^t S$ with form $\langle X,y\rangle$ for $p^t X=x$. The index of $p^tK^\perp$ in $p^t S$ is the size of that intersection by annihilators. A lift of x can be adjusted to annihilate K precisely when it annihilates the intersection, since characters induced by $S[p^t]$ on K have that intersection as common annihilator.

For realization, increase every cyclic length in S by m, retaining the integer numerators of pairing entries in denominators $p^{\min(a_i,a_j)}$ and increasing the denominator exponents by m. Choose representatives respecting symmetry or alternation. The resulting P is perfect since the matrix pairing order-p generators against cyclic generators is unchanged modulo p, and any nonzero radical contains order-p elements. Identify $S=nP$ with $\langle nu,nv\rangle_S=n\langle u,v\rangle_P$. As $nK=0$, K is orthogonal to S inside P. Take $H=K^\perp_P/K$, F induced by inclusion and $B([u])=nu$. Double annihilation gives perfection and the displayed scaling gives adjointness. This construction needs only $nK=0$, so also works for line probes with $n=p$ regardless of source exponent.

**Cancellation test.** To read the pairing on a list of k labelled elements $x_i$, take S equal to G plus a reference $(\mathbb Z/n)^{2k}$. For a candidate numerator matrix C of the same symmetry type, use reference numerator matrix
$$\begin{pmatrix}-C&I\\ \sigma I&0\end{pmatrix},$$
where $\sigma=1$ for symmetric and $-1$ for alternating forms, with zero diagonal required for alternating C. This reference is invertible even at two, by its block equations. Generate K by $(x_i,e_i)$ with the first k reference basis vectors. Then $|K|=n^k$ regardless of relations among the $x_i$. The restricted numerator matrix is the unknown matrix minus C. Therefore

$$|nH|=|S|/n^{2k}\quad\Longleftrightarrow\quad C\text{ is correct modulo }n.$$

Read symmetric diagonal entries first with $k=1$, then each off-diagonal with $k=2$ and the diagonals fixed. Alternating diagonals are given. At most n candidate tests per entry suffice. This recovers the labelled form on generators without dividing by two. It assumes an observer can request the specified reductions and read their sizes. Building orthogonal complements oneself generally requires access to the pairing. Thus it is an identifiability result under stronger measurements, with no claim that the original unlabelled readings or geometric maps supply them.

## 3. MODULE-035 · Modules, homology and a limit on reconstruction

Let R be a discrete valuation ring with uniformizer $\pi$, fraction field L and finite residue field of size q. Use finite-length modules, length in place of base-p logarithm, $L/R$-valued perfect bilinear forms and $\pi$ in place of p. All the preceding arguments carry over with q in the line counts. Indeed cyclic lengths exist by the structure theorem, length is additive, and $\operatorname{Hom}_R(-,L/R)$ is exact since $L/R$ is divisible over a PID. It preserves length by the cyclic computation. This gives double annihilators. The enlarged pairing construction uses powers of $\pi$ and the same residue matrix. Alternating planes split by taking a maximum-order generator and a partner with primitive pairing, then their orthogonal complement. In even residue characteristic the parity argument uses the nonzero linear functional summing three coordinates, whose square is their sum of squares. This gives $(q-1)q^{d-1}$ nonzero vectors, hence $q^{d-1}$ lines. The odd case uses a residue nonsquare. Thus the same sharp thresholds hold for these modules.

For chain maps F and B with $FB$ chain homotopic to $\pi^m$, the induced maps on finite-length homology have the scalar relation in each degree. The elementary image count in v34 applies degreewise. With perfect pairings and adjointness on homology the radical formula follows there as well. If the required probe families are available in a degree, recovery applies to that homology module. For an abstract example, any module map lifts to a chain map on length-one free resolutions by lifting generators and then their relations. Two lifts of the same map are homotopic since their degree-zero difference factors through the injective target differential, giving the homotopy. Thus the module experiments can be implemented on such resolutions up to homotopy.

**Limitation.** Let C have R in degrees 1 and 0 with differential $\pi$, and D have R in degrees 2 and 1 with differential $\pi$. A map C to D that is identity in degree 1 and zero elsewhere is a chain map. It induces zero on all homology, just as the zero map does. Yet a null homotopy would express the identity in degree 1 as a sum of two multiples of $\pi$, impossible. Degreewise observations therefore cannot recover every chain map up to homotopy.

## Reproduction and priorities

Run `python3 diagnostics/distance35.py`. The finite search compares equal-size types with lengths 1 through 5, symmetric dimensions 2 through 6 and alternating dimensions 4, 6, 8 at 2, 3, 5. It uses standard finite-field counts for possible nonzero self-values per block, minimizing distance separately per column. A separate loop enumerates lines for the explicit examples. The calibration check enumerates restricted radicals after diagonal cancellation on invertible two-by-two matrices over the indicated residue rings. A separate cyclic test enumerates the image modulo the kernel in the enlarged group for n equal to 2, 3 and 4. These checks do not certify the proofs. Review especially the damage model, the two distinct symmetric witnesses, access to calibrated measurements and the chain-homotopy distinction.
