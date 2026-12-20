# Version 34 · Recovering a group from damaged measurements

Research draft for independent review, following [v33](https://github.com/WillyNilsson/AstrasMathematicalUniversality/pull/17). All groups are finite abelian p-groups. A pairing is biadditive with values in $\mathbb Q/\mathbb Z$. The goal is the abstract group type. Distinct symmetric forms on that group can give the same data. No claim of priority or formal verification.

## 1. BASE-034 · What the argument actually uses

Write $h_t(G)=\log_p|p^tG|$, $t\ge0$, and $d=\dim G[p]>0$. A cyclic factor of order $p^a$ has length a. Then $h_t-h_{t+1}$ counts factors longer than t. In particular $h_t\ge h_{t-1}-d$ for positive t.

Let $F:G\to H$ and $B:H\to G$ satisfy $FB=p^m$ on H. Write $M=BH$ and $K=\ker F$. Counting the image $F(p^tM)$ gives

$$h_t(G)-h_{t+m}(H)=\log_p [G:M+G[p^t]]+\log_p |K\cap p^tM|.$$

Indeed multiplication by $p^t$ identifies the first index with $[p^tG:p^tM]$. This proves nonnegativity and implies that the loss is zero exactly when

$$M+G[p^t]=G\quad\text{and}\quad K\cap p^tG=0.$$

The first condition permits replacing $p^tM$ by $p^tG$ in the second. Composition adds losses with the depth shifted by the first scalar exponent, directly by telescoping. This part uses no pairing.

For a line kernel $K\subset G[p]$ put $V_t=G[p]\cap p^tG$. The exact extra condition to obtain equality whenever $K\not\subset V_t$ is $M+G[p^t]=G$ at those depths. It suffices to check this at the first such depth by nesting. For example, take $G=C_p\oplus C_{p^3}$, project F to the second factor and let $B(y)=(0,py)$. Although $FB=p$, at depth one K lies outside $V_1$ and the loss is one. The scalar condition alone cannot guarantee equality.

Perfect symmetric or alternating pairings and adjointness imply the extra condition automatically. Then $M=K^\perp$ by finite duality and the annihilator of $M+G[p^t]$ is $K\cap p^tG$. In particular the first index equals $|K\cap p^tG|$. These observations isolate sufficient assumptions for recovery and an exact criterion for one measurement to preserve a depth. Other observation models may need different assumptions.

## 2. SYMMETRIC-034 · Lines and their realization

Use adjoint maps with $FB=p$. A line has height parameter a if $K\subset V_{a-1}$ but $K\not\subset V_a$. Its measured tail is $y_t=h_{t+1}(H)$. For $t\ge a$ there is zero loss. For $0\le t<a$ write $x=p^t X$ for a generator x of K. The second term in §1 is one precisely when $\langle X,x\rangle=0$, since the lift then belongs to $K^\perp$. All lifts give the same value because $x\in p^tG$. For $t<a-1$ choose X divisible by p, forcing the value to vanish. Consequently

$$y_t=h_t(G)-2\mathbf1_{t<a}+\epsilon\mathbf1_{t=a-1},$$

where $\epsilon=1$ for nonzero self-pairing at the final lift and zero otherwise. For alternating forms it is always zero. For symmetric forms the last loss can be one. The reconstruction in §3 only uses the distinction between zero and positive loss.

**Realization of all lines.** Every such paired G admits a larger perfectly paired P with $pP\simeq G$ as groups and
$\langle pu,pv\rangle_G=p\langle u,v\rangle_P$ under this identification. Here is a construction including $p=2$. Choose cyclic generators of lengths $a_i$, and write pairing entries as $b_{ij}/p^{\min(a_i,a_j)}$ with integer representatives respecting symmetry or skew symmetry and zero diagonal in the alternating case. Enlarge each length by one and retain the numerators. The identity follows directly. The pairing on P is perfect because the matrix pairing its order-p generators against its cyclic generators, in units of $1/p$, is identical modulo p to that for G. Explicitly entry ij is zero for $a_i>a_j$ and $b_{ij}$ otherwise. A nonzero radical would contain an order-p element.

Identify G with $pP$. Any line K of $G[p]=P[p]$ is isotropic in P since $P[p]\subset pP$. Set $H=K^\perp/K$ using the pairing on P. This quotient is perfectly paired by double annihilation. Inclusion of G followed by projection gives F, since $pP\subset K^\perp$. Define $B([u])=pu$. It is well-defined, both composites equal p, and for $x=pv$ we have

$$\langle F(x),[u]\rangle_H=p\langle v,u\rangle_P=\langle x,B([u])\rangle_G.$$

Thus all lines are available in this abstract model. Moreover $|H|=p^{d-2}|G|$. With known d the full size of any undamaged target in this construction supplies $h_0(G)$. A strict majority of correct target sizes suffices by median. Arbitrary adjoint maps need not have this calibration. Realization by maps between manifolds or by isogenies is a separate question.

**Limits.** With only tails and known $d=1$, the standard cyclic forms of lengths one and two both give the all-zero tail. Source size cannot simply be dropped from a uniform symmetric result. Even with size known, on $C_3$ the coefficients $1/3$ and $2/3$ define nonisometric forms (every unit square is one modulo 3) with identical tails. The recovered object is the group.

## 3. ROBUST-034 · A recovery rule with errors and erasures

Assume d and $h_0$ are known or calibrated. At each positive depth t we receive possibly unlabelled measurements bounded above by $h_t$ when correct. Up to s planned entries can be missing and up to b of the remaining entries can be arbitrarily wrong. These positions may change at each depth. Suppose whenever $h_t>h_{t-1}-d$ at least $2b+s+1$ planned readings attain $h_t$ before damage. Assume there are at least $b+1$ surviving entries per depth.

Let $q_t$ be the $(b+1)$-st largest surviving reading. Starting at the known size, use

$$\widehat h_t=\max(\widehat h_{t-1}-d, q_t).$$

At most b readings can exceed $h_t$, so $q_t\le h_t$. At a strict step there remain at least $b+1$ correct readings equal to $h_t$. At other steps the first term suffices. Induction proves exact recovery. Stop at zero and continue with zeros. The multiplicity of length t is $h_{t-1}-2h_t+h_{t+1}$. A truncated observation window generally certifies only the differences supported by that window.

**A checkable design.** For line probes satisfying §1, equality holds precisely outside $V_t$. At each strict step $V_t$ is proper, since $h_{t-1}-h_t<d$ means a factor has length at most $t-1$. Thus it suffices to have more than $2b+s$ planned lines outside every hyperplane. This is equivalent to retaining a spanning family after any $2b+s$ deletions. In the alternating case the shortest length has multiplicity at least two by symplectic splitting, so one can instead test subspaces of codimension two. This yields the v33 span guarantee in the undamaged alternating case. These are sufficient uniform tests. The data need not identify the individual lines once the design is guaranteed.

For one probe on every line with $d\ge2$, a hyperplane misses $p^{d-1}$ lines by counting nonzero vectors modulo scalars. Therefore the symmetric guarantee is

$$2b+s<p^{d-1}.$$

For alternating pairings the codimension-two version gives $2b+s<p^{d-2}(p+1)$. The verification of a design and calibration of size are separate from recovery. Repeating each of d independent probes $2b+s+1$ times gives a simple alternative when repetitions are available and counted individually.

**Sharp rank-two boundary.** Give the two sources with length lists $(1,4)$ and $(2,3)$ diagonal symmetric pairings with numerator one. Both have $d=2,h_0=5$. The single line on the longer factor has identical tail in the two cases. Each other line projects nontrivially to the unique shortest factor, so its final lift has nonzero self-pairing. With trailing zeros suppressed after depth three the readings are

| Source lengths | One long line | Each of p other lines |
|---|---|---|
| (1,4) | (3,1,0,0) | (4,3,2,1) |
| (2,3) | (3,1,0,0) | (3,2,1,0) |

The two right-hand columns of measurements differ on p lines between sources. For $2b+s=p$ erase s of those lines and replace b of the remaining readings on each side so both observations contain b copies of each differing tail and one common tail. This defeats even observations labelled by the same coordinate lines. For $p=5$ two errors are always correctable, whereas two errors and one erasure can cause ambiguity. This proves sharpness in rank two, without asserting optimality at higher ranks.

## 4. Reproduction

Run `python3 diagnostics/recovery34.py`. The first diagnostic constructs the enlarged groups by coordinates, enumerates orthogonal complements and counts images modulo each kernel. It compares with the self-pairing formula using the P pairing, which requires division of the generator by $p^{t+1}$ in P. The noise test uses the rank-two diagonal formula at primes 2, 3 and 5 for all pairs of lengths from 1 through 6. It enumerates placements of whole-row deletions and corruptions within the bound, using both low and high replacement extremes. The order statistic is monotone. The proof covers arbitrary values and depth-dependent damage. The last check compares the common and differing rows in the boundary example. Counts measure test inputs, not independent mathematical results.

Priority for review is the enlarged pairing construction, the exact equality criterion and the distinction between the uniform span guarantee and sharpness only in rank two.
