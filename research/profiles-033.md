# Version 33 · Composition, reconstruction and three-manifold covers

Research draft for review. These arguments stand independently of the arithmetic conjectures in [v32](https://github.com/WillyNilsson/AstrasMathematicalUniversality/pull/16). No formal verification or originality claim. All groups below are finite abelian p-groups. A profile records $h_t(G)=\log_p|p^tG|$ for $t\ge0$, with zeros continued indefinitely. The difference $h_t-h_{t+1}$ counts cyclic factors of length greater than t, where length a means order $p^a$.

## 1. COMPOSE-033 · A single kernel for a chain

Give G and H perfect pairings into $\mathbb Q/\mathbb Z$, either both alternating or both symmetric. Let $F:G\to H$ have adjoint B with $FB=p^m$ on H. For instance, compose m maps satisfying the one-step condition and take their adjoints in reverse order. No reverse composite identity is needed.

Set $K=\ker F$, $D_t=K\cap p^tG$. On $D_t$ use $c_t(x,y)=\langle X,y\rangle$ for $p^tX=x$. This is independent of the lift since y is divisible by $p^t$. Lifting both entries shows that the symmetry type is preserved. Write $R_t$ for its radical. Then

$$|p^{t+m}H|=|p^tG|/(|D_t|\,|R_t|).$$

Indeed $BH=K^\perp$ by perfect duality, so $p^{t+m}H=F(p^t K^\perp)$. The index of $p^t K^\perp$ in $p^t G$ is the index of $K^\perp+G[p^t]$ in G, hence $|D_t|$ by annihilators. A lift X of $x\in D_t$ can be adjusted by $G[p^t]$ to annihilate K precisely when it already annihilates $D_t$. The adjustment characters on K have common annihilator $D_t$, so finite duality gives every character trivial there. Thus $K\cap p^t K^\perp=R_t$, proving the formula.

Write $L_t(F)=\log_p(|D_t||R_t|)$. For a second map J after F satisfying its own scalar condition, subtraction of profiles gives

$$L_t(JF)=L_t(F)+L_{t+m}(J).$$

Here m is the length of the first chain. Even for a two-step chain the composite kernel can have order-$p^2$ elements. The radical must be taken on the actual intersection, not just its p-torsion.

The first m entries of the target profile are absent. This is sharp as a depth cutoff. From the zero group one can reach a standard paired plane of exponent $p^m$ in m steps, successively embedding by multiplication by p with reduction as adjoint. One can also stay at zero. The source and composite kernel are identical in both chains, and the targets differ at depth $m-1$.

## 2. RECOVER-033 · How much observation is enough?

Assume now G is nonzero with a perfect alternating pairing. Write it as standard paired planes with sorted lengths $a_1\le\cdots\le a_r$. To see this decomposition, choose an element of maximum order and a partner giving a pairing of that order. Their plane is perfect, so split it off orthogonally and repeat. Let $d=2r=\dim G[p]$ be known.

An experiment uses a map F with $FB=p$ whose kernel is one line $\ell$ of $G[p]$. Observe only the tail $y_t=h_{t+1}(H)$ of the target profile. Write $a(\ell)$ for the smallest length on which that line has nonzero component. Then $\ell\subseteq p^t G$ exactly for $t<a(\ell)$. An alternating form on a line vanishes, so §1 gives

$$y_t=h_t(G)-2\,\mathbf1_{t<a(\ell)}.$$

Equivalently, the observed tail is the profile of the original list of planes with one length $a(\ell)$ shortened by one. Drop a zero length. No target size or label is required.

**Availability in the abstract model.** Given a generator x of the line with $a=a(\ell)$, choose $p^{a-1}X=x$. Then X has order $p^a$ and is primitive in at least one length-a plane. A partner in that plane pairs with X to order $p^a$. Split off their perfect plane. There use the diagonal map $(p,1)$ in this basis, with adjoint $(1,p)$. On each remaining length-b plane embed by p into a length-$(b+1)$ plane with reduction as adjoint. This realizes the line and both composites are p. No availability of these maps as arithmetic isogenies is assumed.

### A sharp guarantee by span

If the observed kernel lines span at least $d-1$ dimensions, their unlabelled tails determine G. Indeed all lines missing the shortest planes lie in a space of dimension at most $d-2$. Some observed line therefore meets a shortest plane in projection. Its tail is componentwise largest by the displayed formula. Select that tail, recover its plane lengths by the second differences $(y_{t-1}-2y_t+y_{t+1})/2$ for $t\ge1$, and pad with zero to r planes if necessary. Increase its smallest length by one. This reconstructs the source up to paired isomorphism. The zero tail must be retained for a single length-one plane.

This guarantee is sharp for $d\ge4$. For d=4 compare lists $(2,4)$ and $(3,3)$. Observe all lines of the second plane's order-p subgroup in each. The observed span has dimension two. Every tail comes from $(2,3)$ in both experiments, even though the sources have different exponents. For larger even d append identical length-five planes on both sides. Take a basis of the original second plane's order-p subgroup and add each extra basis vector to the first of those two vectors. Use only these $d-2$ independent lines. Each has the required nonzero projection. This is a worst-case span statement, not a necessity for a well-chosen experiment.

### A second recovery method from totals

If all lines are available, even the sum $S_t$ of tails at each depth suffices. Put $N(s)=(p^s-1)/(p-1)$ and $M=N(d)$. There are $N(h_t-h_{t+1})$ lines in $G[p]\cap p^tG$. Thus

$$S_t=M h_t-2N(h_t-h_{t+1}).$$

Start with $h_0=S_0/M+2$ and recover successive differences by strict monotonicity of N. The number M of experiments also determines d. This method uses no matching of observations across depths. In both methods the output is a group type. Specific generators and the original maps cannot in general be recovered.

## 3. COVER-033 · An application to topology

Let $q:\widetilde M\to M$ be an orientation-preserving finite covering of connected closed oriented three-manifolds of degree $p^m$. Take G and H to be the p-primary torsion in first integral homology upstairs and downstairs. Their rational linking pairings are perfect symmetric forms by Poincaré duality and the coefficient sequence $\mathbb Z\to\mathbb Q\to\mathbb Q/\mathbb Z$ (the connecting map identifies rational-mod-integer characters modulo rational lifts with torsion in degree two, and restriction identifies that quotient with characters of torsion).

Take F to be pushforward and B transfer. Then $FB=p^m$ by counting sheets. For a torsion cycle x upstairs, bound a multiple by a two-chain C. Intersecting its pushforward with a cycle downstairs counts exactly the intersections of C with all lifts, with signs by orientation. Dividing by the multiple proves adjointness modulo integers. Thus §1 applies. The other composite is generally a sum of deck transformations for a regular cover. This example explains why omitting a reverse scalar condition matters.

**Worked family.** Let $a,b\ge1$. Cover the lens space $L(p^{a+1},1)$ by $L(p^a,1)$ and form a connected sum downstairs with $L(p^b,1)$. Remove the p balls above the gluing ball, attaching one punctured copy of the second summand at each. On torsion, using standard generators and consistent orientations, we obtain

$$G=C_{p^a}\oplus(C_{p^b})^p,\quad H=C_{p^{a+1}}\oplus C_{p^b},\qquad F(x,y_1,\ldots,y_p)=(px,\sum_i y_i).$$

Here $C_n$ is cyclic of order n. The linking coefficients are reciprocals of the orders up to the common orientation sign, from the lens-space gluing description. The transfer reduces the first coordinate and repeats the second. For $p=2,a=b=1$ the source has order eight. K is the diagonal line in the last two summands and is its own restricted radical. The formula gives $|2H|=8/(2\cdot2)=2$, agreeing with $H=C_4\oplus C_2$.


## Diagnostics and review

Run `python3 diagnostics/profiles33.py`. The two-step tests multiply explicit determinant-p matrices on standard planes. The reconstruction tests build target lengths directly for all partitions of total plane length 1 through 15 at primes 2, 3 and 5. They check the totals and every subset of possible observed lengths containing the shortest. They do not enumerate all maps. The covering tests enumerate the kernel and restricted radical for the displayed lens-space family. These are checks of finite algebra, independent of the topological identification.

Review priorities are the single-sided scalar hypothesis, the abstract realization of line kernels, the precise span guarantee, and the lens-space pushforward convention. The alternating-line argument does not automatically extend to symmetric forms. No claim is made that the results apply to arbitrary maps or that all required probes exist in an arithmetic family.
