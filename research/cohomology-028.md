# Version 28 · Cohomology, query costs and a genus-one obstruction

Proof drafts for independent review. Classical ingredients are named below. No priority or Lean verification claim. The simplicial cohomology of a compatibility complex and the Galois cohomology of a curve play different roles.

## 1. INDUCED-028 · Detecting failure on the right subset

A sensor permits a nonempty reply set R(x) at each state x. Its compatibility complex K consists of finite subsets admitting a common reply, including the empty face. Write K[W] for the induced complex on W. Use reduced simplicial cohomology over the field of two elements. We use only finite W, including when the state space is infinite.

**Test.** For a set W of r distinct states, r at least two,

$$\dim\widetilde H^{r-2}(K[W])=\begin{cases}1&\text{if W is minimally incompatible},\\0&\text{otherwise.}\end{cases}$$

If W is a face its complex is a simplex. Otherwise the induced complex lies in its boundary. In that boundary an (r−2)-cycle over the field of two elements has equal coefficients on all facets, since each pair meets along a ridge shared by exactly those two. A missing facet therefore kills the only possible nonzero top cycle. With all facets present the sum is a cycle and cannot be a boundary. For r=2 use the augmented boundary on vertices. Homology and cohomology dimensions agree over a field.

Consequently the count of minimal failures of order r equals the sum of these ranks over all r-element W. Keeping the labels recovers all minimal nonfaces and hence the entire finite compatibility relation. The test is exact but may require exponentially many subsets. A single global cohomology calculation loses information. For example, adjoining a cone vertex makes any complex contractible while preserving its old induced failures.

**Examples from v27.** On n integer sites, degree r−1 monic polynomials with small evaluation tolerance gave a sensor compatible on exactly the sets of size at most r−1. For completeness, on [1,n] take coefficient vectors in the cube of radius $(n+1)^{r-1}+1$ and require $|P(x)|\le1/(2r)$. Any r−1 sites can be roots. On r integer sites the Lagrange formula for the leading coefficient would bound 1 by $r/(2r)$, impossible. Thus the count is $\binom nr$. The same test applies to the abstract sensor returning any r−1 element set containing the state.

In the v27 arithmetic example take states all nonzero linear functionals on a binary r-space and replies all nonzero vectors killed by the given functional. A set is incompatible exactly when it spans the dual. The minimal failures are precisely the bases, numbering

$$\frac{1}{r!}\prod_{j=0}^{r-1}(2^r-2^j).$$

The global complex has a different invariant. Its nonempty face poset maps each nonspanning set to all nonzero elements of its span. This increasing idempotent map induces a homotopy equivalence with its image by the order homotopy lemma (the identity is pointwise below the closure). The image is the poset of nonzero proper subspaces, and the face poset realizes the barycentric subdivision. By the classical Solomon–Tits theorem for the binary building, the only nonzero reduced Betti number is in degree r−2 and is $2^{\binom r2}$. For r=3 that is eight global classes and 28 minimal failures. These counts answer different questions.

## 2. COST-028 · What topology predicts about reconstruction

Let K be on n labeled states. Let $f_j$ count faces with j vertices, $f_0=1$. Define

$$e(W)=\sum_{i\ge-1}(-1)^{i+1}\dim\widetilde H^i(K[W]),\qquad E_k=\sum_{|W|=k}e(W).$$

Here $e(\varnothing)=1$ by the augmented convention. Euler–Poincaré gives $e(W)=\sum_{S\subseteq W,\ S\in K}(-1)^{|S|}$. Summing over W and inverting gives

$$\sum_k E_k z^k=\sum_j(-1)^j f_j z^j(1+z)^{n-j},\qquad
f_j=\sum_{k=0}^j(-1)^k\binom{n-k}{j-k} E_k.$$

The second equality also follows by summing $\sum_{W\subseteq S}(-1)^{|W|}e(W)=\mathbf1_{S\in K}$ over j-element S. Thus just the n+1 aggregated signed numbers determine the largest compatible group size $f=\max\{j:f_j>0\}$. This is an elementary inversion related to the standard use of induced homology in combinatorial commutative algebra.

**An exact budget.** Offer this sensor plus one sensor per pair i,j, whose two reply fibers exclude just i and just j respectively. Replies are adversarial with no cross-call constraint beyond a common true state. The minimum deterministic adaptive budget for exact identification is $\min(n-1,f)$. Pair calls alone remove one surviving state per call. Asking the distinguished sensor first leaves at most f candidates. For the reverse inequality fix a largest fiber F. Before a distinguished call, an adversary can remove at most one candidate per pair call and keep F represented until at least f such calls. If the distinguished sensor is used earlier, give the fixed reply for F and repeat it thereafter. At least f−1 pair calls and that distinguished call are required. If the distinguished sensor is never used, at least n−1 pair calls are required.

The formula gives r−1 for the polynomial example with $2\le r\le n$, and $2^{r-1}-1$ for the binary example with $r\ge2$. The computation is a way to extract a cost from topological data. If the largest fiber size is already given, direct counting is simpler.

**Two limits.** On n states a star graph and a simplex on n−1 vertices with one pendant edge are both contractible and can be realized by sensors returning any containing facet. With the pair menu, their budgets are 2 and n−1 for n at least three. Even the aggregate data per sensor fail for arbitrary joint menus. On four states two identical deterministic partitions $12|34$ leave pairs indistinguishable forever. Replace the second partition with $13|24$ and two calls identify every state. The individual complexes agree up to relabeling, so all their aggregate counts agree. Keeping the labeled induced tests for each sensor recovers the maximal fibers, hence the finite minimax decision recursion of v26.

## 3. QUARTIC-028 · A geometrically irreducible family

Let D be the product of a nonempty set S of distinct primes congruent to 1 modulo 8. Consider the smooth projective double cover of the projective line given by

$$C_D:\quad 2y^2=x^4-D.$$

For $p\in S$ define $\eta_p=2^{(p-1)/4}\bmod p$, regarded as a sign since 2 is a quadratic residue. We give the classical Reichardt–Lind argument at D=17 and a simultaneous sign version for these products.

**Claim.** Every $C_D$ has points over the reals and every p-adic field. If $\prod_{p\in S}\eta_p=-1$, it has no rational point. A positive product only passes this test. No sufficiency for rational points is claimed.

### Geometry and local points

Use a second chart $t=1/x$, $w=y/x^2$, so $2w^2=1-Dt^4$. The four finite branch points are simple. This gives geometric irreducibility since the right side is not a square over the algebraic closure's rational function field. The charts are smooth, including at infinity. Riemann–Hurwitz gives genus one. At infinity $2w^2=1$, so there are no rational points there.

- Over the reals take x large.
- At $p\mid D$ use $x=1$. The residue equation $2y^2=1$ has a nonzero solution and Hensel's lemma applies.
- At 2 take y=0 if D is 1 modulo 16, and y=2 if D is 9 modulo 16. Then $D+2y^2$ is 1 modulo 16. Choose x equal to 1 or 3 to match its fourth power modulo 32. The residual valuation is at least 5, greater than twice the derivative valuation 2. Strong Hensel lifting gives the required x.
- For every odd prime l outside S the same two charts give a smooth projective genus-one reduction. The Hasse–Weil bound gives at least $l+1-2\sqrt l>0$ points. A smooth point lifts.

### The arithmetic obstruction

Suppose a rational point exists. Write $x=X/Z$ with coprime integers X,Z and $Y=yZ^2$. Then $2Y^2=X^4-DZ^4$. The reduced denominator of Y has square dividing 2, so Y is integral. It is nonzero.

At each $p\in S$, X is a unit. Otherwise Z is a unit and the right side has valuation one, impossible. Hence Y is a unit and $a=Y/X^2$ modulo p satisfies $a^2=1/2$. Euler's criterion gives

$$\left(\frac{Y}{p}\right)=a^{(p-1)/2}=2^{-(p-1)/4}=\eta_p.$$

For any odd prime l dividing Y, we have $l\notin S$ and l cannot divide Z by coprimality. Thus D is a fourth power modulo l, so $(D/l)=1$. Quadratic reciprocity gives $\prod_{p\in S}(l/p)=1$. The factors −1 and 2 have positive symbol at every p in S. Multiplying over Y forces $\prod_{p\in S}(Y/p)=1$, contrary to a negative product of the forced signs. At D=17 the single sign is $2^4=-1\bmod17$. This is the classical failure of the Hasse principle on the Reichardt–Lind curve.

### Exactly what the compatibility complex detects

Retain the necessary condition that odd prime divisors l of Y lie outside S and satisfy $(D/l)=1$. The vectors of symbols at S realized by nonzero integers coprime to D satisfying **this relaxed condition** are exactly

$$A=\{(s_p)_{p\in S}\in\{1,-1\}^S:\prod_p s_p=1\}.$$

Necessity was proved above. For sufficiency prescribe one nonzero residue modulo each p with symbol $s_p$. By the Chinese remainder theorem and Dirichlet's theorem choose an odd prime l in the resulting reduced residue class, prescribing odd parity as well. Reciprocity gives $(D/l)=1$, so Y=l realizes the vector. This is a relaxation of the quartic equation, which actually forced fourth powers at prime divisors. We do not infer rational points from these witnesses.

Now take S as the states and $R(p)=\{s\in A:s_p=\eta_p\}$ as replies. For $r=|S|\ge2$ and negative sign product, all proper groups are compatible. Assign the specified signs and use an omitted coordinate to fix parity. The whole set fails. Thus the induced obstruction in §1 is a single class in degree r−2. For r=1 the single constraint has empty reply set and the obstruction is already direct. The topology records the failure of these sign constraints once reciprocity supplies them. It does not derive reciprocity or compute the cohomology of the curve.

**Example.** $D=17\cdot41\cdot97=67609$. All three signs are negative. Each pair can be extended by a positive third sign, while the three forced negatives violate parity. The sign complex is a triangle boundary. As a control, D=113 has positive sign and $(x,y)=(5,16)$ is a rational point.

**Availability of every order.** Both signs occur infinitely often among primes 1 modulo 8 by the classical Chebotarev density theorem. Indeed $L=\mathbb Q(\zeta_8,\sqrt[4]2)$ is Galois over the rationals and quadratic over $K=\mathbb Q(\zeta_8)$. The positive fourth root is not in K since it generates a nonnormal field by Eisenstein and its real embedding, whereas every subfield of the abelian extension K is Galois. Its square is in K. The order-two kernel over K is normal and its nonidentity element is central. Chebotarev supplies infinitely many unramified primes for each of the two singleton conjugacy classes in this kernel. They split in K, hence are 1 modulo 8. The Frobenius action on the fourth root is multiplication by $2^{(p-1)/4}$ after reduction. Thus either sign can be prescribed, and one negative with r−1 positives suffices.

### Connection to actual arithmetic cohomology

Let J be the Jacobian of $C_D$. By standard genus-one torsor theory, $C_D$ represents a class in $H^1(\mathbb Q,J)$, trivial exactly when the curve has a rational point. Local solubility puts it in the kernel of localization, the Tate–Shafarevich group of J. The double cover gives a rational divisor of degree two (the fiber at infinity), so the degree-two Picard torsor is trivial. Its class is twice the degree-one class, which corresponds to the curve. Hence the negative-product examples yield a nonzero class of order two in $\mathrm{Sha}(J/\mathbb Q)$, where $\mathrm{Sha}$ denotes the Tate–Shafarevich group. This consequence uses the torsor facts separately. The simplicial class above and the arithmetic torsor class belong to different cohomology theories. Varying D also varies the problem, giving no conclusion about finiteness for any fixed J.

## 4. Checks and review

Run `python3 diagnostics/cohomology.py`. Exact boundary-matrix calculations test all 114 labeled complexes on four vertices containing every vertex, selected contractible and skeleton examples, and binary examples through dimension four. Local checks cover the 23 negative-sign primes up to 1000, selected products with two through nine factors, finite good-prime point counts, residues and a positive control. They do not prove all-place statements or certify the torsor arguments.

Review the primitive-coordinate valuation argument, the relaxed sign-vector interpretation and the two cohomology theories separately. The classical curve, building theorem, Euler inversion, reciprocity argument and genus-one torsor theory require literature attribution before publication. No claim is made that the family or its sign formulation is new.
