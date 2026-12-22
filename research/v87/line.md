# V87 · A formula for the local value of a tensor on a line

LINE-087. Proof draft for independent review. This argument uses the three rules of [Simultaneous adelic comparison, Definition 1.2][sa] and the classical matrix blow-up theorem. It does not assume uniqueness of the functionals in that manuscript. It concerns a fixed nonarchimedean place at **positive** scale. See [the short note](../findings-087.md) for what this does and does not say about number theory, and [the determinant corollary](determinants.md) for a shorter proof at first order in an important special case.

## 1 · Statement

Use a number field $K$ with fixed finite place over $p$, its discrete valuation ring $O$ in $K$, uniformizer $\pi$, and normalized integer valuation $\nu(\pi)=1$. Denote its residue field by $k$. Fix an extension of the place to $\overline{\mathbb Q}$ and keep this normalization there. Write $\theta=\lambda\log(p)/e>0$ with $e=\nu(p)$. All logs are natural.

Suppose $P$ on placed tensors over $\overline{\mathbb Q}$ obeys the following rules.

* Products add and $P(c)=-\theta\nu(c)$ for a nonzero scalar.
* Local linear maps with integral entries cannot increase $P$. Legs at the same point may be grouped, reordered or separated.
* At two points distance $\ell>0$ apart, a diagonal matrix with nonzero entries $d_i$ has value
  $$\ell\log\sum_i \exp(-\theta\nu(d_i)/\ell).$$

The last rule follows from the direct sum axiom applied to scalars. No direct sum formula at three or more points is needed. In particular a unit wire of dimension $d$ between those two points has value $\ell\log d$. Invertible integral basis changes with integral inverses preserve value. Smith elimination and the two-point rule give, for a nonsingular $b$ by $b$ matrix $Y$ across distance $L$,

$$
P(Y)\ \ge\ L\log b-\frac{\theta}{b}\nu(\det Y).
\tag{1}
$$

This is the arithmetic-geometric mean inequality. The entries lie in some finite extension, so ordinary discrete valuation Smith elimination suffices.

Let $T\ne0$ have its legs grouped at sites $x_0<\cdots<x_m$ on a Euclidean line, $m\ge1$. Write $\ell_j=x_j-x_{j-1}$, $L=\sum_{j=1}^m\ell_j$. Write a minimal matrix product representation

$$
T_{a_0\ldots a_m}=A_{0,a_0}\cdots A_{m,a_m},
\qquad A_{j,a}:V_{j+1}\longrightarrow V_j,
\qquad V_0=V_{m+1}=K.
$$

Here $r_j=\dim V_j$ for $1\le j\le m$ is the rank across the cut just before $x_j$. Minimal means that at each cut the prefix products span the dual of $V_j$ and the suffix products span $V_j$. Such a representation exists over $K$. For example take $V_j$ to be the span of columns indexed by suffixes in the cut matrix. Fixing the last index of a prefix gives the linear map to the next shorter prefix space. Coordinate evaluations give the spanning dual. The end spaces can be identified with $K$ using the tensor itself at the full prefix.

Choose a basis $b_{ji}$ of each $V_j$ and two lists of real numbers $f_{ji},g_{ji}$. Use the unit basis on the end spaces and fixed weights $f_0=g_{m+1}=0$. In the chosen bases require

$$
\nu((A_{j,a})_{ih})+f_{ji}-g_{j+1,h}\ \ge\ 0\quad\text{for all }j,a,i,h .
\tag{2}
$$

Put $\nu(0)=+\infty$, $w_{ji}=g_{ji}-f_{ji}$ and

$$
Z_j=\sum_i e^{-\theta w_{ji}/\ell_j},
\qquad F=\sum_{j=1}^m\ell_j\log Z_j .
$$

**Proposed line theorem.** Every such $P$ has the **same** value on $T$,

$$
\boxed{\displaystyle P(T)=\min_{\text{bases over }K,\ f,g\text{ satisfying }(2)} F .}
\tag{3}
$$

The minimum is taken over ordinary bases and real numbers. There is no tensor power in this optimization. Tensor powers enter the proof. Neither an efficiency claim nor an assumption that all spectra on a plane agree is intended.

The three-site case has a particularly simple form. After deleting redundant endpoint coordinates by integral basis changes, write the tensor as a list of matrices $M_a$ with the label $a$ at the middle site. In integral invertible endpoint bases, split off row and column costs $u_i,v_h$ subject to $u_i+v_h\le\nu((M_a)_{ih})$. Minimize

$$
\ell_1\log\sum_i e^{-\theta u_i/\ell_1}+
\ell_2\log\sum_h e^{-\theta v_h/\ell_2}.
\tag{4}
$$

Indeed this is the factorization of the two outer wire matrices in Smith form, absorbing the integral basis changes into the middle tensor. Section 6 also certifies (4) directly.

## 2 · An upper bound and attainment

For rational weights take compatible roots of $\pi$. At site $j$ replace each entry by $\pi^{f_{ji}-g_{j+1,h}}(A_{j,a})_{ih}$. These are integral by (2). Between adjacent sites put diagonal wires with entries $\pi^{w_{ji}}$. Contract by the integral site tensors, retaining the physical indices $a$. The extra powers cancel along each path. The result is $T$ and the sum of the wire values is $F$. This gives $P(T)\le F$. Rational weights approximating any real solution of (2) exist by rational polyhedrality in a fixed basis. This proves the upper bound also for real weights.

Here are details that ensure an optimizer exists even though bases may change. A list $f_i$ in a basis $b_i$ defines a split additive norm

$$
f\Big(\sum_i c_i b_i\Big)=\min_i(\nu(c_i)+f_i).
$$

A pair of such norms on a space has a simultaneous splitting basis over $K$. To see this, take bases $a_i,b_h$ for the first and second norms, express $a_i=\sum_h C_{hi}b_h$, and pivot at a nonzero entry minimizing $\nu(C_{hi})+g(b_h)-f(a_i)$. Replace $b_h$ by $a_i$ in the second basis. The minimum in that column ensures the change and its inverse preserve the weighted norm, with the corresponding new weight $g(a_i)$. For every $i'\ne i$, subtract $(C_{hi'}/C_{hi})a_i$ from $a_{i'}$. The minimum in the pivot row ensures this preserves the first splitting. Recurse on the span of the remaining $b$'s. The sorted differences $w_i$ are independent of the simultaneous basis. The $i$th smallest is

$$
\max_{\dim U=r-i+1}\ \inf_{0\ne v\in U}\big(g(v)-f(v)\big).
$$

Use the span of the last $r-i+1$ basis vectors for one bound and intersection with the span of the first $i$ for the other. Thus the sorted differences are continuous in the uniform metric on nonzero vectors.

Condition (2) means $f_j(A_{j,a}v)\ge g_{j+1}(v)$. One can add a constant $c_j$ to both $f_j$ and $g_{j+1}$ at each interior site, with $c_0=c_m=0$. This shifts every difference on edge $j$ by $c_{j-1}-c_j$ and preserves $F$. Arrange all edge minima $\min_i w_{ji}$ equal. Because $F\ge-\theta\sum_j\min_i w_{ji}$, on a sublevel $F\le B$ all $g_j\ge f_j-C$ with $C$ fixed.

Use the spanning prefixes and (2) to bound $g_j$ from above by the ordinary minimum coordinate valuation plus a constant. In detail, for each prefix functional $u$ on $V_j$ we have $\nu(u(v))\ge g_j(v)-(j-1)C$. A finite basis of such functionals suffices. For each spanning suffix vector $v$ we have $f_j(v)\ge -(m-j)C$ by the same composition from the other end. Expressing vectors in a finite basis of suffixes bounds $f_j$ from below by the minimum coordinate valuation minus a constant. The relation between $f_j$ and $g_j$ now bounds both in both directions.

The family of split norms within such bounds is compact. Its unit lattices lie between two fixed powers of $\pi$ times the reference lattice and there are only finitely many because the residue field is finite. Rescale a splitting basis by powers of $\pi$ to weights in $[0,1)$. It is a basis of the unit lattice. A lift of any fixed representative of this basis modulo $\pi$ has the same splitting with those weights. Indeed a change congruent to the identity and its inverse preserve the norm since the weight spread is less than one. There are finitely many choices of representatives, and passing to the closed cube $[0,1]^r$ gives convergent subsequences with split limits. The constraints are closed. Together with simultaneous splitting and the displayed min-max formula, this proves attainment. Feasibility follows by taking sufficiently loose scalar weights separately on the two sides of each interior site and at the free sides of the endpoints.

## 3 · What optimality implies at each site

Define the positive probability list on each edge and the trivial list at each end by

$$
q_{ji}=e^{-\theta w_{ji}/\ell_j}/Z_j,\qquad q_0=q_{m+1}=(1).
$$

Order each basis by decreasing probability. Reduce each normalized site tensor to a list $N_a$ of matrices over $k$. At equality in (2) use the residue of the unit part $\pi^{-\nu(A_{ih})}A_{ih}$ of the entry, and elsewhere put zero. This definition works for real weights.

For a probability list $q$ and a subspace $U$ of its coordinate space let $q_{\min}(U)$ be the minimum sum of weights of a set of $\dim U$ coordinates that give an isomorphism on $U$. Define $q_{\max}$ by a maximum. These definitions apply equally to dual coordinate spaces. For decreasing $q$, initial coordinate flags $E_i$ and $q_{d+1}=0$,

$$
q_{\min}(U)=\sum_{i=1}^d(q_i-q_{i+1})\dim(U\cap E_i).
\tag{5}
$$

Choose a basis by elimination from the last coordinate backwards. In each prefix exactly $\dim(U\cap E_i)$ pivots suffice and fewer are impossible. In particular $q_{\min}$ is supermodular under sum and intersection.

At a site write $q=q_j$, $s=q_{j+1}$. A zero pair consists of row-test and column-test subspaces $U,V$ with $u^\mathsf{t}N_a v=0$ for all $u\in U,v\in V,a$. We use subspaces over $\bar k$.

**Local condition.** At an optimum, at every site and for every zero pair,

$$
q_{\min}(U)+s_{\min}(V)\le1 .
\tag{6}
$$

**Proof.** Suppose some pair violates (6). The maximum exists since each weight sum has finitely many possible values. For maximizing pairs $(U,V),(U',V')$ both $(U+U',V\cap V')$ and $(U\cap U',V+V')$ maximize. They are zero pairs and (5) gives the claim by adding their scores. Thus there is a unique maximizing pair with largest possible first space and smallest second space. One way to see uniqueness is to maximize $\dim U-\dim V$ among the maximizers and use the first operation. This pair descends to $k$ since it is invariant under residue Frobenius, as can also be seen from its reduced echelon bases.

The only nonzero entries of $N_a$ have $f_{ji}=g_{j+1,h}$ modulo one. Simultaneously rescale the row coordinates in each fractional class by one scalar and the matching columns by its inverse. This preserves the zero pairs and their scores. Uniqueness forces the chosen spaces to split by fractional class. Here the scalars are in the infinite field $\bar k$, so each class can be separated even if $k$ has two elements. Take echelon bases within those classes, pivoting from the last coordinate backwards. The pivot sets $I,J$ have masses $q_{\min}(U),s_{\min}(V)$. Each pivot uses only coordinates of at least its probability, hence of no larger $w$.

At an interior site implement those row and column additions in the *unscaled* adjacent edge bases. To add $c$ times row $i'$ to row $i$ in the residue tensor, use coefficient $\tilde c\,\pi^{f_{ji'}-f_{ji}}$ in the output coordinate change. To add $c$ times column $h'$ to column $h$, use $\tilde c\,\pi^{g_{j+1,h}-g_{j+1,h'}}$ in the input basis change. Here $\tilde c$ is an integral lift and the exponents are integers by the splitting into classes. In either change both edge norms stay split with the same weights. For the other norm this follows respectively from $w_{ji}\ge w_{ji'}$ and $w_{j+1,h}\ge w_{j+1,h'}$. The inverse additions satisfy the same inequalities. Thus no other site's feasibility changes.

The block $I\times J$ is now strictly slack in (2) for every physical index. Decrease $f_{ji}$ on $I$ and $g_{j+1,h}$ outside $J$ by the same small $\epsilon>0$. Only that slack block gets a tighter constraint. The derivative of $F$ is

$$
-\theta\big(q(I)+s(J)-1\big)<0.
$$

At site zero a violation requires the full scalar test on the left. Increase the right $g$ on $J$ alone. At the final site a violation requires the full scalar test on the right. Decrease the left $f$ on $I$ alone. Both decrease $F$. This proves (6).

## 4 · Why the condition survives tensor powers

Let $\mathcal N(U)=\operatorname{span}_a N_a^\mathsf{t}U$. By complementary minors, $s_{\min}(W^\perp)=1-s_{\max}(W)$. Thus (6) is equivalent to

$$
q_{\min}(U)\le s_{\max}(\mathcal N(U))\quad\text{for every }U.
\tag{7}
$$

**Tensorization lemma.** If (7) holds for two matrix lists with probabilities $(q,s)$ and $(q',s')$, it holds for their tensor product list with probabilities $(q\otimes q',s\otimes s')$.

**Proof.** For any ordered list of coordinates of a subspace, keep each coordinate functional that is independent of its predecessors on that subspace. This gives a coordinate basis. In a block order the contribution of a block is computed by applying the same rule to the projection of the subspace with all earlier blocks set to zero. This follows by restriction to the joint kernel of the earlier coordinate functionals.

Start with any subspace of the product input. Scan blocks in order of increasing $q'$ and within each block by increasing $q$. The resulting sum of product weights is at least the minimum. Apply the first matrix space, retaining the second coordinate. In each block the new projected subspace contains the first matrix space applied to the old projected subspace. By (7), scanning inside the block now by decreasing $s$ gives a total at least as large. Maximum coordinate weight is monotone under subspace inclusion, since independent coordinate functionals extend to a basis.

Next change from the order with outer key increasing $q'$ and inner key decreasing $s$ to the order with outer key decreasing $s$ and inner key increasing $q'$. In each adjacent exchange of an inverted pair, the coordinate moved earlier has both $s$ and $q'$ at least as large. The greedy weight cannot decrease. Modulo the preceding span the only change in chosen weight occurs for two dependent nonzero classes, when only the earlier one is kept. The span after both coordinates is the same.

Finally apply the second matrix space within each new block and use (7) with $q',s'$. The resulting basis has weight at most the maximum for the output. The two successive spans are exactly the span of the tensor product maps on the original subspace. This proves the lemma, including subspaces that are not products.

## 5 · From subspaces to an actual determinant

We use the following standard theorem over an algebraically closed field, including positive characteristic. A space of square matrices with no shrunk subspace admits an invertible matrix blow-up. In other words, for a list $C_a$ of size $D$, if every zero pair has dimension sum at most $D$, then $\sum_a C_a\otimes X_a$ is invertible for some common size $t$ of the square matrices $X_a$. See [Ivanyos, Qiao and Subrahmanyam, §1, especially Definition 1.2 and the following paragraph][iqs]. Direct sums of the $X_a$ permit any multiple of a working size.

**Replication lemma.** Suppose (6) holds and $q_i=n_i/D$, $s_h=m_h/D$ are rational. Make $n_i$ copies of row $i$ numbered $1,\ldots,n_i$, and $m_h$ copies of column $h$ numbered $1,\ldots,m_h$. There are matrices $X_a$ of size $t\max n_i$ by $t\max m_h$ such that

$$
\sum_a N_a\otimes X_a
$$

is invertible on the selected rows $(i,b,u)$ with $b\le n_i,\ 1\le u\le t$ and corresponding selected columns. Both selected sets have size $Dt$.

**Proof.** Before the size-$t$ amplification, the block at copy numbers $b,c$ can be any independent linear combination of the $N_a$ restricted to rows with $n_i\ge b$ and columns with $m_h\ge c$. If two test subspaces annihilate every such block matrix, project each to its separate copy slots and span the projections in the original row and column spaces, extending by zeros. These spans $U,V$ are a zero pair for the original list, by independence of the blocks. The dimension of the first test space is at most the sum of the dimensions of its projections, hence at most

$$
\sum_{b\ge1}\dim\big(U\cap\operatorname{span}\{e_i:n_i\ge b\}\big)=D q_{\min}(U).
$$

The same bound for the other space and (6) give dimension sum at most $D$. Apply the square matrix theorem and collect the independent $t$ by $t$ blocks into $X_a$. This step is essential. Ordinary scalar combinations can all be singular.

## 6 · Matching the upper bound

We prove a stronger certificate statement. **Any** feasible data satisfying (6) at every site give equality $P(T)=F$. The optimum constructed above supplies such data.

Take the $n$th tensor power, grouping copies at each site. A bond coordinate is a string $I$, with total weight $W_{jI}=\sum_{\alpha=1}^n w_{j,I_\alpha}$ and probability

$$
Q_{jI}=e^{-\theta W_{jI}/\ell_j}/Z_j^n .
$$

At the outer ends take the one-element list. The residue lists are the tensor powers of the $N_a$, since all slacks are nonnegative and add. Section 4 proves (6) for the product probabilities.

Choose positive integers $n_{jI}$ of common total $D$ per bond, such that $n_{jI}/D$ satisfy (6) at all sites, have the same ordering including ties as $Q_{jI}$, and $n_{jI}\le2D Q_{jI}$. At the ends the single multiplicity is $D$. To justify the choice, within the given ordering (5) makes the constraints linear with integer coefficients. There are finitely many dimension profiles even over an infinite residue field. The system including normalization and ties is a rational polyhedron containing the true probabilities. Approximate them inside that polyhedron, keeping the strict comparisons and relative accuracy. No bound on $D$ is needed.

Apply Section 5 to every site, enlarging to a common $t$ by direct sums. Use integral lifts of the resulting $X_{j,\mathbf a}$ over $\overline{\mathbb Q}$. Only finitely many elements of $\bar k$ are needed. They lift since the residue field of the chosen algebraic closure is algebraically closed. Write $b_j=\max_I n_{jI}$. The selected bond indices form the set

$$
S_j=\{(I,b,u):1\le b\le n_{jI},\ 1\le u\le t\},
\qquad |S_j|=Dt .
$$

For each slot $b=1,\ldots,b_j$ let $c_{jb}$ be the **largest** $W_{jI}$ with $n_{jI}\ge b$. Then

$$
W_{jI}-c_{jb}\le0\quad\text{on } S_j,
\qquad
W_{jI}-c_{jb}>0\quad\text{off } S_j .
\tag{8}
$$

The strict sign is why equal weights must have equal multiplicity.

For now take rational norm weights so that fractional powers of $\pi$ are available. Equivalently, for this fixed $n$ first approximate the original $f,g$ by rational weights preserving every tight equality and strict slack in (2), and all equalities and strict comparisons of the $W_{jI}$. This is a finite rational system, including for the string sums. The residue lists and sets $S_j$ do not change. Use the approximated thresholds for the construction below, and let the approximation tend to the original weights before taking $n$ to infinity. The multiplicities, matrices over the residue field and $t$ stay fixed in this limit.

Supply one auxiliary diagonal wire on each edge $j$, with entries $\pi^{-c_{jb}}$ for the slots $b$, each repeated $t$ times. At each interior site contract the physical index string $\mathbf a$ and the two adjacent auxiliary indices with $X_{j,\mathbf a}$. At the first and last sites keep the exterior indices of size $Dt$. All these maps are integral. The result is a square matrix $Y$ across the full distance $L$.

To compute its determinant, use the normalized site presentation from Section 2 for $T^{\otimes n}$. The matrix $Y$ is a product alternating between two kinds of matrices.

1. The site matrices are $\sum_{\mathbf a} B_{j,\mathbf a}\otimes X_{j,\mathbf a}$ with $B$ the normalized integral site entries. Each minor between the prescribed adjacent selected sets is a unit by Section 5. At an end the corresponding external set is the whole index.
2. The intermediate diagonal matrices have valuations $W_{jI}-c_{jb}$.

In the iterated Cauchy–Binet expansion choose $Dt$ indices on every bond. By (8) the unique cheapest subset on every bond is exactly $S_j$. Its coefficient is a product of units. Every other term has strictly larger valuation, since site minors are integral. Consequently $\nu(\det Y)\le0$ and $Y$ is nonsingular. This is how the argument prevents cancellation **between** adjacent sites.

By (1), monotonicity and the diagonal rule, letting rational approximations converge,

$$
nP(T)\ \ge\ L\log(Dt)-
  \sum_{j=1}^m \ell_j \log\left(t\sum_{b=1}^{b_j} e^{\theta c_{jb}/\ell_j}\right).
\tag{9}
$$

Group the slots by their threshold. At a threshold $W_{jI}$ their number is at most $n_{jI}\le 2D e^{-\theta W_{jI}/\ell_j}/Z_j^n$. There are at most $(n+1)^{r_j}$ distinct weights by letter counts. Thus

$$
\sum_b e^{\theta c_{jb}/\ell_j}
\le 2D(n+1)^{r_j}/Z_j^n .
$$

The cost $L\log(Dt)$ cancels **exactly** because $\sum_j\ell_j=L$. We get

$$
nP(T)\ge nF-\sum_j\ell_j\big(\log2+r_j\log(n+1)\big).
$$

Divide by $n$ and let $n$ grow. This proves the matching bound, hence (3).

For (4), a full row or column rank endpoint over $K$ can be reduced by integral operations to a coordinate inclusion times an invertible square matrix on its virtual space. Equivalently remove redundant physical coordinates via the saturated image over the discrete valuation ring. Use identity endpoint matrices after transferring the square factors to the middle. In (2) optimal endpoint norms can now be taken to be the standard coordinate valuations on the two exterior physical spaces. On the first bond $g_1$ is bounded above by the standard norm and can be increased to it. On the second bond $f_2$ is bounded below by the standard norm and can be decreased to it. Both changes only decrease $F$ by the min-max characterization. Choose simultaneous bases normalized to weight zero for these standard norms. They are integral invertible endpoint bases, and (2) becomes (4).

## 7 · Scope and a geometric obstruction

The order of points is essential. Take a shared label of size $r>1$ at three points with adjacent distances $a,b$ and endpoint distance $c<a+b$. Treating the two edges as a straight chain predicts $(a+b)\log r$ by (3) on the straight placement. The direct sum rule on the actual triangle gives $(a+b+c)\log r/2$. In (9) the matrix reward would have coefficient $c$, leaving an uncancelled $(a+b-c)\log(Dt)$. Even identical site matrices cannot repair that step.

This formula is local. It does not construct the simultaneous adelic laws, compare the cost at all primes with the archimedean norm, or translate the universal tag tests of the Dedekind zeta manuscript to matrix products. Section 6 works for strictly positive scale. The determinant corollary below the main note explains the limit in a class where it can be computed without interchanging an infimum and a limit.

[sa]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf
[iqs]: https://arxiv.org/abs/1512.03531v6
