# Version 27 · How many local checks can agree before compatibility fails?

Draft for independent review. This note uses classical convexity, finite geometry and arithmetic. It makes no claim of novelty or formal verification. Its focus is the same precise question in three settings.

For a state x let R(x) be its nonempty set of permissible replies. Call a group C compatible if the intersection of R(x) over C is nonempty. The finite compatible groups form a simplicial complex (the nerve). Its order-k data records the answers for every group of size at most k. A minimal incompatible group of size r has all its proper subsets compatible. On those r vertices the complex is the boundary of an (r−1)-simplex. This is a statement about intersections. It does not by itself identify different mathematical objects that have the same nerve.

## 1. ORDER-027 · Strict hierarchy with an operational consequence

Take n states. An adversary can give any permitted reply independently on each call, with the same underlying state. The goal is exact identification by deterministic queries in the worst case. Include one sensor for each pair i,j. Its two possible reply fibers are all states except i and all states except j. At each call the adversary can retain all but at most one candidate. Conversely, by choosing two surviving states one can force the removal of one.

**Useful calculation.** Add one distinguished sensor whose largest fiber has size f. The exact adaptive budget is $\min(n-1,f)$. Using it first leaves at most f candidates and then f−1 pair calls suffice. Ignoring it takes n−1 calls. For necessity, fix a largest fiber F. Before the first distinguished call, preserve as many members of F as possible, losing at most one per pair call. If no members would remain, at least f calls were already used. If a distinguished call occurs earlier, give the fixed reply for F and repeat it whenever asked again. A total of at least f−1 pair calls plus that distinguished call is necessary. A branch using only pair calls can be forced to take n−1 by always retaining all but at most one candidate, including after F is exhausted.

For any $2\le r\le n$, compare two distinguished sensors. In A the maximal fibers are all subsets of size r−1. In B the single fiber is the full state space. Both admit a common reply on every group of size below r. At size r their answers first differ. The exact adaptive budgets are r−1 and n−1. When $r\ge3$ both require all $\binom n2$ pair sensors for a fixed design, because only the corresponding pair sensor separates any given pair. Thus for each fixed order, agreement through that order can coexist with an arbitrarily large adaptive gap.

### A finite witness even on an infinite state space

Let X now be arbitrary, t a bounded real target, and the menu have m sensors, each with arbitrary nonempty reply sets. For budget k, let V be the optimal deterministic worst-case absolute error. Repeating a sensor cannot improve the minimax value. One can cache its first answer and simulate repetitions, since the adversary is allowed to repeat that answer. Write $j=\min(k,m)$.

**Claim.** V is the supremum of the same adaptive values on finite initial candidate sets of size at most

$$2\,m(m-1)\cdots(m-j+1),$$

with the empty product equal to one. In particular compactness and attainment of worst replies are unnecessary.

If V is zero the claim is immediate. For any nonnegative threshold a strictly below V, at zero budget choose two states with target gap greater than 2a, using the midpoint characterization of scalar error. For positive budget every possible first sensor has some reply leaving continuation value above a, since otherwise its worst continuation value is at most a. This uses the finite-horizon minimax recursion, with suprema over replies and arbitrary deterministic continuation rules. For each first sensor take the inductive witness within that reply's fiber, omitting the sensor already used. The union defeats every first choice at threshold a. Multiply the bound by m. Restriction cannot increase the value, proving the claim by approaching V from below.

On a finite candidate set, the compatible subsets determine all maximal fibers by inclusion. Contained fibers never raise the worst continuation value since restricting candidates cannot hurt the observer. Therefore agreement through the displayed order determines the adaptive value even on infinite X. For $1\le k\le m$ one may sharpen the order to $2(m-1)\cdots(m-k+1)$ by comparing the two systems separately for each first sensor. Indeed a failing continuation in one has a witness of this smaller size sharing the first reply. In the other it shares some first reply, and all subsequent sensors agree on every subset of that witness. The same strict threshold fails there. Reverse the systems. This is an upper bound on the order needed, with no sharpness claim.

## 2. CONVEX-027 · Continuous observations, dimension and topology

If the reply sets are compact convex subsets of real dimension p, order p+1 determines all intersections. This is Helly's theorem for finite families. For completeness, in a minimal incompatible family of size at least p+2 choose for each member a point lying in all the others. Affine dependence yields two disjoint nonempty groups of the chosen points with intersecting convex hulls, by normalizing the positive and negative coefficients. For each member at least one group avoids its exceptional point, so a point common to the hulls lies in every member, a contradiction. For an infinite family with all finite intersections nonempty, restrict to one compact member and use the finite intersection property. Thus for m such sensors one may use the smaller of the geometric and budget-dependent order bounds.

**Sharp continuous realization.** Let $p=r-1$, $X=[1,n]$, and $M=(n+1)^p+1$. Put $P_u(z)=z^p+\sum_{j=0}^{p-1}u_j z^j$. The replies at x are

$$R(x)=\{u\in[-M,M]^p: |P_u(x)|\le 1/(2r)\}.$$

Every group of at most p points has a common reply. Take a monic polynomial with those roots, repeating roots to reach degree p. The sum of absolute coefficients is at most $(n+1)^p$ by multiplying the linear factors. On any r distinct integer sites, interpolation of the leading coefficient would give

$$1=\left|\sum_i\frac{P_u(x_i)}{\prod_{j\ne i}(x_i-x_j)}\right|\le r/(2r)=1/2,$$

which is impossible. On the finite prior of integer sites the maximal fibers are exactly all p-element subsets. On the entire interval, very close groups of r points may remain compatible.

The sets are full-dimensional compact convex and vary continuously in Hausdorff distance. For a sequence approaching x, compactness of the cube and closed inequalities give the upper inclusion in the limit. Conversely the coefficients of $(z-x)^p$ satisfy all inequalities strictly. Mixing each feasible u slightly toward that point gives a uniform positive margin at x, which persists nearby by uniform continuity on the cube. The displacement can be made uniformly arbitrarily small. This gives the lower inclusion.

The comparator with constant reply set equal to the cube agrees through order p on the entire interval. If continuous pair sensors are also desired, on integer sites prescribe reply intervals [0,0] at i, [1,1] at j and [0,1] elsewhere, interpolating both endpoints linearly between sites. The maximal fibers on the integer prior are the required pair fibers. Embed intervals into the cube by padding with zeros. Exact identification costs in §1 concern that finite prior. The witness theorem concerns arbitrary state spaces and bounded scalar loss.

For any selected r integer sites the nerve is the boundary of a simplex, hence has the topology of a sphere of dimension r−2. This describes the abstract complex. No topology of a space of arithmetic roots is inferred.

## 3. PLACES-027 · A local-global obstruction of every order

A place of the rationals means a prime p, with completion $\mathbb Q_p$, or the real place. For a finite set S of distinct nontrivial rational square classes choose representatives a and set

$$F_S(z)=\prod_{a\in S}(z^2-a),\qquad R(v)=\{a\in S:a\text{ is a square in }\mathbb Q_v\}.$$

The common reply is a **factor label**. Different completions need not supply the same numerical root. Each nonempty R(v) gives a local root of the product. There is no rational root because every class is nontrivial. The extra condition that several places admit the same factor is stronger than ordinary pointwise local solvability.

**Construction.** Fix $r\ge2$. Choose distinct positive primes $p_1,\ldots,p_r$ congruent to 1 modulo 8, each a quadratic residue at all the others. One may recursively choose the next prime congruent to 1 modulo eight times the product of those already chosen, by Dirichlet's theorem on primes in arithmetic progressions. Quadratic reciprocity gives the reverse residue conditions. Take all $2^r-1$ nonempty squarefree products of these primes. They are distinct nonsquare classes by their valuations.

Index the labels by nonzero vectors in $\mathbb F_2^r$ (indicating included primes). At every place the admissible labels are the nonzero part of the kernel of at most one binary linear equation.

- At the real place and at 2 all products are squares locally, by positivity and the odd unit criterion modulo 8.
- At $p_j$ precisely the products omitting $p_j$ are squares, by parity of the valuation and the residue assumptions on the other factors.
- At every other odd prime, all products are units. The Legendre symbol is multiplicative and a nonzero square residue lifts to a local square by Hensel's lemma. Hence square status is one parity equation.

Thus every group of fewer than r places shares a label. The r designated primes together leave only the zero vector, which is excluded. On s designated primes there are exactly $2^{r-s}-1$ surviving labels. The nerve on the designated sites is exactly the same simplex boundary as in §2. This gives a reducible polynomial with a root in every completion and no rational root, with a prescribed first failure of common-factor compatibility.

**Concrete example.** For r=3 choose 17, 89 and 257. These are 1 modulo 8 and pairwise quadratic residues. Any two places anywhere share a locally solvable factor among the seven. The designated pairs (17,89), (17,257), (89,257) leave just the labels 257, 89, 17 respectively. No factor works at all three. For r=2 the construction gives the familiar three-factor pattern with 17, 89 and their product.

### Minimality among products of rootless rational quadratic factors

**Claim.** If every set of fewer than r places shares a factor in the model above, then $|S|\ge2^r-1$. At equality S is exactly the set of nonzero vectors of an r-dimensional square-class subspace, and its image in each local square-class space has dimension at most one. Conversely these two conditions suffice. A general irreducible rational quadratic can be encoded by its discriminant, so the count concerns distinct nontrivial square classes, independent of repetitions.

**Realizing linear functionals.** Let W be the span of S inside $\mathbb Q^*/\mathbb Q^{*2}$. Every binary linear functional on W occurs as the local nonsquare bit at infinitely many odd primes away from the support. To see this, extend the functional to the space generated by −1, 2 and the odd primes in squarefree representatives. These generators are independent. Prescribe the signs of $(-1/p)$ and $(2/p)$ by choosing the appropriate odd class modulo 8. For each odd generator l prescribe $(l/p)$ by choosing a nonzero residue or nonresidue for p modulo l, accounting for the fixed reciprocity sign. The Chinese remainder theorem combines these requirements into a reduced residue class. Dirichlet's theorem supplies the primes. Thus S meets every subspace of W of codimension at most r−1, by taking a basis of its annihilator and realizing the functionals at distinct primes.

**Finite geometry.** This is the binary projective blocking-set bound associated with the classical Bose–Burton theorem. Here is a direct proof. A set of nonzero vectors meeting every subspace of codimension at most r−1 requires ambient dimension at least r. Whenever the dimension exceeds r and a nonzero point is missing, quotient by the line through that point. No label becomes zero. The image still meets every required subspace by inverse images. Continue until dimension r or until all nonzero points occur. In dimension r every line must be met. Either way at least $2^r-1$ points are necessary.

At equality the dimension cannot exceed r. Otherwise S spans W but is missing a sum of two distinct members a,b, since closure under all sums after adjoining zero would give all W. Quotienting by the missing sum identifies a and b, violating the bound in the quotient. Hence S consists of all nonzero vectors in dimension r.

**Exceptional places.** At equality, if the localization map on W at one place has rank k at least 2, its kernel has dimension r−k. Choose r−k further good primes whose linear functionals restrict to a basis of the dual of this kernel. All these places together kill every label using at most r−1 places, impossible. Conversely ranks at most one imply the required common label by dimension. Realizing a basis of the full dual also proves failure at some r places.

### Back to adaptive decisions

At equality choose one good prime for each nonzero functional, giving $n=2^r-1$ states. Use the factor-label sensor and the auxiliary pair sensors from §1. Each nonzero label is annihilated by $2^{r-1}-1$ nonzero functionals. Thus the largest fiber has exactly this size and the optimal adaptive identification budget equals $2^{r-1}-1$. Replacing the sensor by a constant leaves every test below order r unchanged but raises the budget to $2^r-2$. These pair sensors are auxiliary mathematical tests. They are not claimed to be natural local arithmetic observations.

## 4. Scope and checks

Run `python3 diagnostics/hierarchy.py`. The finite checks use exact dynamic programming for 16 identification games, interpolation on integer priors, all nonempty binary vector subsets in dimensions two through four for the indicated thresholds, and local residue checks for explicit prime lists through r=8. They do not prove assertions about infinitely many places or continuous input spaces.

Review priorities are the finite witness quantifiers, the realization of arbitrary binary characters at unramified primes, and necessity of the local rank condition at equality. Standard ingredients include Helly's theorem, quadratic reciprocity, the local square criteria, Dirichlet's theorem and projective blocking sets. A literature assessment of the combined formulation remains pending. These examples concern reducible polynomials. They give no inference about the rank conjecture for elliptic curves or the finiteness of Tate–Shafarevich groups.
