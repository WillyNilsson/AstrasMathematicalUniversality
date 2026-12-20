# Version 31 · Extending pairing matrices, a missing quartic and higher orders

Research draft for independent review. The proposed extension argument is in §2. Section 3 gives an explicit candidate for the missing class of v30 without using its analytic rank calculation. Section 4 treats finite groups and an isogeny example. No priority claim, formal verification or assertion that unboundedness of two-primary obstruction groups is new.

## 1. Common setup and a local formula

Let D be a squarefree product of odd primes 1 modulo 8 which are pairwise quadratic residues. Put $E_D:y^2=x^3+Dx$ and $T=(0,0)$. Write $z_d$ for the class in $H^1(\mathbb Q,E_D)$ of the quadratic character of d multiplied by T (bits 0 and 1). Then $z_{de}=z_d+z_e$ and $z_{-D}=0$. Indeed either nonrational point of order two has Galois coboundary $\chi_{-D}T$.

For $d=2,-1$ or a prime dividing D use

$$X_d:\quad y^2=d x^4-m,\qquad m=4D/d.$$

Each X denotes its smooth projective model. Over $\mathbb Q(\sqrt d)$ the map $(x,y)\mapsto(t,z)=(\sqrt d\,x,\sqrt d\,y)$ lands on $z^2=t^4-4D$. This last curve identifies with $Y^2=X^3+16DX$ via $X=2(z+t^2)$ and $Y=2tX$, then with $E_D$ by scaling. Simultaneous negation of t,z translates by T. Hence $X_d$ represents $z_d$.

For d=2 the model becomes $2Y^2=x^4-D$ after scaling y. At odd primes of D take x=1 and lift. At 2 take Y=0 or 2 making $D+2Y^2$ equal to 1 modulo 16, then lift its fourth root from 1 or 3 modulo 32 by strong Hensel. For d a prime divisor use x=0 at d and x=1 at other prime divisors. The residues are nonzero squares by the prime hypotheses. At 2 the infinity points exist since d is a square there. Positive d gives real points and at remaining primes smooth genus-one reduction gives points by Hasse–Weil and lifting. Thus $z_2,z_p$ are in $\mathrm{Sha}(E_D)[2]$, and $z_{-1}=\sum_{p\mid D}z_p$ is there too.

Use the Cassels–Tate pairing in bits (0 or 1 for 0 or 1/2), denoted by brackets. We use its bilinearity, alternation on elliptic curves and the [homogeneous-space definition of Poonen and Stoll, §3.1](https://math.mit.edu/~poonen/papers/sha.pdf). No finiteness assumption is needed here.

**Formula.** For an odd prime q dividing D with $q\ne d$, choose a primitive integer triple

$$d a^2-b^2=m c^2.$$

It exists by mapping $X_d$ to the conic in $[x^2:y:1]$ and using Hasse–Minkowski. Then $[z_d,z_q]$ is the nonsquare bit of a modulo q.

To verify, use $U=X_0^2,V=Z_0^2,Y_0=yZ_0^2$ with $x=X_0/Z_0$, and set $F=daU-bY_0-mcV$, G by reversing the middle sign and L by reversing the last sign. Then

$$FG=4D(cU-aV)^2,\qquad FL=d(bU-aY_0)^2.$$

The function $f=F/V$ has divisor twice the difference between the fiber above the conic tangent point and the infinity fiber of x. This difference represents T since the composition of the two fiber involutions is simultaneous negation of x,y. In detail, after choosing an origin each involution subtracts a point from the sum of its degree-two fiber. Their composition translates by the difference of those sums. If this divisor difference is A, lifting $\chi_q T$ by $\chi_q A$ has coboundary $2\chi_q(\sigma)\chi_q(\tau)A$, giving the quaternion $(q,f)$ as the function-field lift.

The first entry q is locally square at 2, infinity and the other primes of D. At a good odd prime, with primitive local coordinates, F,G,L cannot all vanish in the residue field. Otherwise the two conic points would have disjoint coordinate supports despite each having at least two nonzero coordinates. Thus any nonunit F has even valuation by the identities. At q, a and $X_0$ are units by primitivity and the single factor q in m. Exactly one of F,G is a unit. Either may be used since $(q,4D)_q=1$. The unit reduces to $2daX_0^2$ and $2d$ is a square modulo q. The formula follows by summing local invariants. Calculations on the dense open away from zeros and poles suffice by unramifiedness and continuity.

## 2. EXTEND-031 · A proposed construction for every even rank

**Claim for review.** For every even $n\ge2$ there is D as above with $n-1$ prime factors such that the matrix on $z_2$ and all $z_p$ for $p\mid D$ has rank n. This would give at least $2^n$ elements in $\mathrm{Sha}(E_D)[2]$ for varying curves. It says nothing about unboundedness for a fixed curve or high orders of individual elements.

For n=2 take D=17 and $(a,b,c)=(5,4,1)$ for d=2. Now take an even number $k=n-2\ge2$ of old primes $p_1,\ldots,p_k$ satisfying the hypotheses, with product N. Such primes can be chosen successively by Dirichlet's theorem in the class 1 modulo eight times the preceding product. We will add a single prime l splitting in

$$K=\mathbb Q(\sqrt{-1},\sqrt2,\sqrt{p_1},\ldots,\sqrt{p_k}).$$

Thus l is 1 modulo 8 and satisfies the mutual residue conditions. We compare matrices on different curves by their indexed bits only. There is no assumed identification of their Sha groups.

### 2.1. A variation identity

Use the ordered pairs $(d,q)$ consisting of all pairs in the ordered list $2,p_1,\ldots,p_k$ with the first index earlier, together with $(-1,p_i)$ for all i. For each pair let $K_d=\mathbb Q(\sqrt d)$ and choose an integral element

$$\alpha_{d,q}=b_0+a_0\sqrt d,\qquad N_{K_d/\mathbb Q}(\alpha_{d,q})=q c_0^2$$

with primitive triple. Indeed q is a norm locally everywhere. At q the extension splits, at each odd ramified place the number q is a square in the base field, at 2 it is also square, and at remaining unramified places units are norms. At infinity q is positive. Hasse–Minkowski and clearing denominators suffice. The same applies with l in place of q.

For l avoiding the finitely many old coefficients' prime divisors (ignore zero coefficients), the change of the bit of §1 from D=N to D=Nl equals the nonsquare bit of $\alpha_{d,q}$ at a prime above l. Its two reductions have square product so either choice works.

**First step.** For the old conic set $\gamma=b+a\sqrt d$, of norm $-(4N/d)c^2$. Choose $\beta=B+A\sqrt d$ of norm $l C^2$ with primitive triple and C coprime to every odd prime dividing $2Nc$. This is possible by weak approximation on the rational norm conic. At these places choose integral unit norm-l solutions with denominator one (at split places both components units, at ramified places l is a local square). Clearing denominators after approximation preserves the required units.

The product $\gamma\beta$ gives a new conic triple with denominator coordinate cC. No odd prime divides its content. At an odd prime dividing c the multiplier is invertible modulo that prime and the old pair of coefficients is not both zero. At an odd prime dividing C the old multiplier is invertible there. Only powers of 2 may need removing, harmless for the bit at q. Modulo q the new coefficient of $\sqrt d$ is $aB+bA=a(B+(b/a)A)$, and $(b/a)^2=d$ there. Thus the change is the nonsquare bit of β at q.

**Second step.** Apply quadratic Hilbert reciprocity in $K_d$ to $\alpha_{d,q}$ and β. At split primes over q the two components of β are units with the same square status, and the valuations of α sum to an odd number. The product of the two Hilbert symbols gives the sign of β at q. At l the roles reverse. At other odd primes both valuations are even. Indeed at split odd primes a primitive triple precludes positive valuation in both components, so the even norm valuation forces both even. At inert odd primes a nonunit would force both coefficients and then the denominator coordinate divisible by the prime. At ramified odd primes use the even norm valuation directly.

At split dyadic places each element has components of equal square class because its norm is a square in $\mathbb Q_2$. The two Hilbert symbols cancel. In a dyadic quadratic field each element with square norm has square class coming from $\mathbb Q_2$. Divide by a rational square root of the norm and apply Hilbert 90, using $w/\bar w=w^2/N(w)$. The Hilbert pairing of two base-field classes becomes trivial after quadratic extension by the local invariant formula. At real places the positive norms give equal signs across both embeddings, and complex places contribute trivially. This proves the variation identity.

### 2.2. Independent prescription

The auxiliary classes $\alpha_{d,q}$ are independent modulo squares in K. To see the key point, in $K(\sqrt{\alpha_{d,q}})$ the conjugation changing $\sqrt d$ sends the added root to $c_0\sqrt q/\sqrt{\alpha_{d,q}}$ up to sign. A conjugation changing $\sqrt q$ fixes the added root up to sign. The two lifts therefore anticommute on that root, meaning that their commutator negates it. This computation itself rules out an added root already in K since the base sign changes commute. Both sign changes exist independently by rational square-class independence.

In the compositum of all these extensions the same commutator fixes every other added root. Indeed only the sign changes indexed by the two ends of an edge can fail to commute on its root. There are no repeated unordered edges. The compositum is Galois by the displayed conjugation rule. The commutators thus give every independent sign change over K. These sign changes are central since each base automorphism sends a root to a base multiple of itself or its inverse. By Chebotarev each prescribed sign vector occurs at infinitely many rational primes splitting in K, away from the finite exclusions. The variation identity supplies independent control of all the indicated new bits.

### 2.3. Completing the matrix

On the first k generators $z_2,z_{p_1},\ldots,z_{p_{k-1}}$ prescribe a nonsingular alternating matrix, for example disjoint standard pairs. Force $z_{p_k}$ to pair trivially with these k generators and prescribe $[z_{-1},z_{p_k}]=1$. Since $z_{-1}=z_l+\sum_i z_{p_i}$ on the new curve, this forces $[z_l,z_{p_k}]=1$. The remaining entries involving the last generator do not matter. A radical vector has zero last coefficient by pairing with $z_{p_k}$, then zero first k coefficients by nonsingularity, and finally zero remaining coefficient. This proves the claim subject to the preceding comparison.

For old primes 17,89 the diagnostic verifies all 32 variation patterns using triples on 32 different extensions. One prime realizing the prescribed block is 1889. The finite checks do not replace the field-theoretic independence proof.

## 3. PARTNER-031 · A missing class for D=16769

Take $D=41\cdot409=16769$. In v30 the class $z_2$ paired trivially with $z_{41}$ and $z_{409}$. Indeed $(a,b,c)=(131,28,1)$ solves the §1 conic for d=2 and 131 is a square at both primes. Alternation also kills its self-pairing.

A representative found using PARI/GP 2.17.2, via `ell2cover(ellinit([16769,0]))`, is the smooth projective model W of

$$y^2=R(x)=20x^4+91x^3+93x^2+172x-50.$$

The following argument checks the candidate directly. For coefficients a,b,c,d,e in descending order the classical binary quartic invariants are $I=12ae-3bd+c^2=-3D$ and $J=72ace+9bcd-27ad^2-27b^2e-2c^3=0$. The standard Jacobian model $Y^2=X^3-27IX-27J$ scales to $E_D$. The discriminant of R is $-4D^3$. At odd primes away from D use smooth reduction and Hasse–Weil. At 41 and 409 take x=0, since −50 has roots 14 and 175 respectively modulo those primes. The real leading coefficient is positive. At 2 use homogeneous coordinates $(X,Z)=(1,11)$. The homogenized value is $-490844=4(-122711)$ with odd part 1 modulo 8. This proves local solubility. The degree-two map to the x-line kills the torsor class by 2, using its rational degree-two fiber.

Write $U=X^2+7XZ-5Z^2$, $V=X^2-2XZ+6Z^2$, and use Y for the weight-two coordinate. Then

$$Y^2=4U^2+11UV+5V^2,\qquad (8U+11V-4Y)(8U+11V+4Y)=41V^2.$$

These quadratics have resultant 1636. The map $[U:V:Y]$ to the smooth conic has degree two since the rational function U/V on the x-line has degree two. The tangent at $[1:0:2]$ gives $F=8U+11V-4Y$. On W the function $F/Z^2$ has divisor twice the difference between the conic fiber there and the infinity fiber of the x-map. This difference is nonzero in the Jacobian. Otherwise the two degree-two pencils would coincide up to a change of target coordinate by Riemann–Roch. But the conic map separates the two signs of Y at a general x. Hence the difference represents the unique nonzero rational two-torsion point T.

By the same divisor lift as §1 the quaternion $(2,F/Z^2)$ computes the pairing of W with $z_2$. At 41 and 409 and infinity, 2 is a square. At any remaining odd prime, if both factors vanished modulo the prime then V and U would vanish together, impossible away from the resultant. The product identity therefore gives even valuation whenever F is a nonunit in primitive coordinates. At 2 the point above has $U=-527,V=705$, so $F=3539-4Y\equiv3\pmod8$ since Y is even. The symbol $(2,F)_2$ is negative. One local point suffices for this evaluation because $z_2$ is locally trivial and the lift therefore comes from the constant local Brauer group by the homogeneous-space definition.

Thus the proposed pairing bit is **one**. This detects the original curve $2y^2=x^4-16769$ by an explicit partner outside the old span, without the analytic rank calculation. It also shows why the old tangent table alone misses the obstruction. We can also compute the whole matrix. The conic for d=41 has triple $(-14,80,1)$, with −14 a nonsquare modulo 409. For pairing W against $z_q$ for q=41 or 409, use the same function with quaternion $(q,F/Z^2)$. Only q contributes by the good-prime argument and splitting at all other exceptional places. At x=0 the two chosen local roots give $F=26-4Y$ reducing to −30 modulo 41 and −674 modulo 409, respectively a nonsquare and a square. Thus in order $z_2,z_{41},z_{409},W$ the proposed matrix is

$$
\begin{pmatrix}
0&0&0&1\\
0&0&1&1\\
0&1&0&0\\
1&1&0&0
\end{pmatrix}.
$$

Its determinant is one over the binary field. In fact only the two disjoint pairings of $z_2$ with W and $z_{41}$ with $z_{409}$ and the two old zeros in row one are needed. This gives four independent classes and at least 16 elements in the two-torsion of Sha, subject to the pairing argument. Equality would still need an upper bound.

## 4. LAYERS-031 · Prime-power information

Let G be a finite abelian p-group with a perfect alternating pairing into $\mathbb Q/\mathbb Z$, as for the p-primary part of a finite elliptic-curve Sha. Put $V_j=G[p]\cap p^{j-1}G$. For $x,y\in V_j$ choose $p^{j-1}X=x$ and set $b_j(x,y)=\langle X,y\rangle$ in the order-p subgroup, identified with $\mathbb F_p$. Changing X by a point killed by $p^{j-1}$ has no effect because y is divisible by that power. Lifting both arguments shows alternation.

In a standard symplectic plane of exponent $p^e$, the pairing of the lifted first generator with the second order-p generator is $p^{e-j-1}$ modulo one for $j\le e$. It vanishes when $j<e$ and is $1/p$ when $j=e$. For $j>e$ the layer vanishes. Such planes split off by choosing an element of maximum order and a partner giving a primitive pairing value, then taking the orthogonal complement. Consequently the radical is $V_{j+1}$ and $\operatorname{rank} b_j$ counts cyclic factors of order exactly $p^j$. A matrix of rank r on a sample of this layer guarantees at least r such factors. Ranks on different layers give the lower bound $p^{\sum_j j r_j}$ using the sampled ranks. This works also at odd primes. It requires actual divisibility and pairing data. A large binary rank on the first layer alone does not force any order-four element.

### A lower bound through order eight without an absolute BSD order

Revisit 2742b1 and 2742b2 from the earlier notes. In the models $y^2+xy=x^3+x^2+ax+b$ use respectively $(-10616841,-13319381691)$ and $(-169869321,-852229595835)$. PARI/GP 2.17.2 on these minimal models gives conductor 2742, root number +1, torsion order 2, Tamagawa products 4 and 2, and [ellrank](https://pari.math.u-bordeaux.fr/dochtml/html/Elliptic_curves.html#ellrank) data [0,2,0,[]] for both. These are external computational inputs.

The script gives a lower bound greater than 0.5 for half the first curve’s central value. By modularity and the sign, it is $\sum a_n q^n/n$ with $q=\exp(-2\pi/\sqrt{2742})$. Direct point counts and the Hecke recurrence give the first hundred coefficients. Use $0.886<q<0.888$ from elementary Taylor bounds and tail at most $2(0.888)^{101}/(1-0.888)$ by the divisor bound. Gross–Zagier and Kolyvagin give rank zero and finite Sha. The descent data therefore imply two cyclic 2-primary factors on each curve and neither is of order exactly two. Each group is a single paired plane with exponent at least four.

Complete the square and translate the rational two-torsion x-coordinates 3762 and −30101/4 to zero. The first equation becomes $y^2=x(x^2+Ax+B)$ with $A=45149/4$, $B=31850496$. The second has coefficients $-2A,A^2-4B$ with $A^2-4B=457/16$. The standard two-isogeny with $x'=x+A+B/x$, $y'=y(1-B/x^2)$ pulls back the invariant differential unchanged. Both curves have two real components. The kernel lies in the identity component since zero is the largest root on the first curve. A point on the negative bounded component has $0\le x'<A$, on the bounded component of the second curve (the larger positive root is $A+2\sqrt B$). Thus the map is onto over the reals and the first total real period is twice the second. Cassels' isogeny invariance now gives an order ratio of four for second Sha over first, by the period and Tamagawa ratios. The second exponent is therefore at least eight. This argument uses no tabulated analytic Sha order and gives lower bounds, without constructing order-eight torsors.

For an odd-prime application, v16's degree-13 comparison for 14450ba1 and 14450ba2 gives a kernel dimension difference of two on Sha under its stated inputs, hence an order-13 pair on the larger side. That example is reused here, not independently recomputed. The new layer formula applies to odd primes with the same proof.

## 5. Reproduction and priorities

Run `python3 diagnostics/extension31.py`. The script contains primitive triples found with PARI qfsolve, tested without PARI. To repeat the 2742b inputs use `E=ellinit([1,1,0,a,b])` and inspect `ellglobalred(E)`, `ellrootno(E)`, `elltors(E)`, `ellrank(E)`. Finite checks do not certify the number field argument or the cohomology comparison.

Review §2 first, especially normalization of primitive norm triples, Hilbert symbols above 2, and simultaneous prescription via commutators. Then independently verify the Jacobian normalization and tangent divisor in §3. Section 4 separates a general finite-group calculation from its arithmetic inputs. Literature comparison should include known unboundedness results for Sha, isogeny descent and Rédei symbols before any claim of originality.
