# V87 · What a small change of probabilities reveals

REFIT-087 and DESIGN-087. Hand proofs, with [independent finite tests](../../diagnostics/curvature87.py). This is a return to the static observation problem of [V85](../findings-085.md) and [V86](../findings-086.md). The dynamical questions in those notes are separate.

**Main point.** Charge for different reports using the geometry of the two arithmetic constructions. Measure the change in price under a small shift of the hidden probabilities. The second difference gives a sum of the information measurements used in V86, provided we specify **when we adjust for nuisance parameters**. One adjustment common to all the reports can retain information that disappears in every separate fit. With this convention one can even use yes-or-no questions to measure every direction exactly. For equally likely states, attaining the best general width bound for such a system is equivalent to the existence of a Hadamard matrix of the corresponding order.

## 1 · Curvature of a price

Let $\mu$ have full support on $n\ge3$ states. Use the real centered functions $H=L^2_0(\mu)$ with inner product $\langle u,v\rangle=\sum_i\mu_i u_i v_i$. Write $P_j$ for conditional expectation given a deterministic report $f_j$. On $H$ it is orthogonal projection onto the centered functions $S_j$ of that report.

At fixed law take the price with the price of the complete copies removed. By [the additive placement, §1](placement.md), or by [the overlap formula, §5](finite.md) with $j$ indexing whole cut tuples, it is
$$
G(\mu)=\sum_j d_j H_\mu(f_j),\qquad d_j\ge0.
$$
Here $H_\mu(f_j)$ means entropy in natural units. Keep the sites and weights fixed as the law varies. On rational laws the same entropies are available from the diagonal arithmetic readings in [sampling.md](sampling.md). Use continuity for the numerical extensions and take derivatives **of these real values**. We require no differentiable family of arithmetic points.

For $z\in H$ set $\mu_\pm=\mu(1\pm t z)$ coordinatewise, $0<|t|\|z\|_\infty<1$. Then
$$
Q(z)=\lim_{t\to0}\frac{2G(\mu)-G(\mu_+)-G(\mu_-)}{t^2}
=\sum_j d_j\|P_j z\|^2
=\langle z,Kz\rangle,\qquad K=\sum_j d_j P_j . \tag{1}
$$
In fact the quotient lies between $Q(z)$ and
$$
Q(z)\left(1+\frac{h^2}{6(1-h^2)}\right),\qquad h=|t|\|z\|_\infty.
$$
For each report value of mass $p$, its perturbed masses are $p(1\pm t u)$ with $u$ the conditional mean of $z$. Its contribution before division by $t^2$ is $p$ times
$$
(1+s)\log(1+s)+(1-s)\log(1-s)
=\sum_{\ell\ge1}\frac{s^{2\ell}}{\ell(2\ell-1)},\qquad s=t u.
$$
Differentiate twice to check the series. Bound the terms after the first by a geometric series using $|s|\le h$. The zero direction is immediate. Taking a finite difference of **optimized** prices would change the calculation.

**The inverse measurement.** Let $\Phi(\nu)=B H(\nu)+G(\nu)$ include the complete copies with $B>0$. Suppose arbitrary real rewards $c_i$ can be used in $L(c)=\max_\nu(\Phi(\nu)+\sum_i\nu_i c_i)$. At
$$
c_i=B\log\mu_i+\sum_jd_j\log\mu\{l:f_j(l)=f_j(i)\}
$$
the unique maximizer is $\mu$, by the first derivative and strict concavity. For any direction $z\in H$,
$$
\frac{d^2}{ds^2} L(c+sz)\big|_{s=0}
=\langle z,(B\,\mathrm{Id}+K)^{-1}z\rangle. \tag{2}
$$
Indeed in coordinates $\nu=\mu(1+v)$ the Hessian of the objective in $v$ is $-(B\,\mathrm{Id}+K)$ at zero. The first-order equation has a differentiable interior solution by invertibility. Its derivative in $s$ is $(B\,\mathrm{Id}+K)^{-1}z$. The first derivative of the maximum is the mean of $z$ under that solution. This proves (2). The reward hypothesis is substantive. A prescribed coefficient valuation can restrict the available directions.

## 2 · Two ways of making the fit

Let $r\in H$ be a target score and $U\subseteq H$ the nuisance subspace. At one report,
$$
J_j=\min_{u\in U}\|P_j(r+u)\|^2
=\|P_{S_j\cap U^\perp}r\|^2 .
$$
Indeed the orthogonal complement of $P_j U$ inside $S_j$ is $S_j\cap U^\perp$. This is precisely the separate reading of [V86, §A](../findings-086.md). If $u_j$ attains this minimum, then
$$
\min_{u\in U} Q(r+u)-\sum_j d_jJ_j
=\min_{u\in U}\sum_jd_j\|P_j(u-u_j)\|^2. \tag{3}
$$
This is Pythagoras. All minima exist by projection onto finite-dimensional images. Equality of the two ways of fitting means that a single $u$ realizes all the required images at positive weights. One may also minimize the finite difference over admissible $u$ before taking the limit. The lower estimate from §1 and the upper estimate at a fixed minimizing $u$ give the same answer.

For example, take independent fair signs $X,Y$, $r=(X+Y)/\sqrt2$ and $U=\mathrm{span}(X-Y)$. Give the signs to opposite observers at unit distance from the center. Each separate reading is zero. One adjustment cancels $X$, a different one cancels $Y$. The shared minimum is **one**, since $Q(r+t(X-Y))=1+2t^2$. No observer has been given a joint report.

## 3 · Binary questions sufficient for every direction

Consider the additive arrangement of [placement.md](placement.md) with a single site for each binary question, Euclidean half-perimeter $D$ of the whole configuration and complete records on the base. We ask for $K=\mathrm{Id}$ on $H$. This is equivalent to $Q(z)=\|z\|^2$ for all scores by polarization. In (3) the common minimum then equals the full-information minimum for **every** $r,U$. The price of the complete copies has been subtracted in (1). Leaving it in would allow the complete record itself to supply information.

**Always possible.** Ask the $n$ singleton questions $\{i\}$ with weights $d_i=1-\mu_i$. Their projections satisfy
$$
(1-\mu_i)P_i z=z_i(\mathbf 1_{\{i\}}-\mu_i).
$$
Summing gives the identity. The unequal-weight construction in [placement.md, §3](placement.md) realizes these weights. They are calibrated at the base law. During a perturbation the weights stay fixed.

**When fewer questions suffice.** Put $m=n-1$. Ignore constant questions and zero weights. Each remaining $P_j$ projects onto the normalized indicator
$$
q_j=\frac{\mathbf 1_{A_j}-p_j}{\sqrt{p_j(1-p_j)}},\qquad p_j=\mu(A_j).
$$
Taking traces gives $\sum_j d_j=m$ and evaluating at $q_j$ gives $d_j\le1$. Thus at least $m$ questions are needed. Exactly $m$ suffice if and only if there are $m$ pairwise independent nonconstant binary questions. Indeed all weights must then be one, and their centered normalized indicators must form an orthonormal basis. This is pairwise independence only.

**Sharp bound on width.** Even allowing more than $m$ questions, the total width obeys
$$
\boxed{D\ge \frac{m}{1-\cos(\pi/m)} .} \tag{4}
$$
Equality is possible exactly under that same pairwise independence condition. To prove this take the disjoint angles $\theta_j$ of [placement.md, (5)](placement.md), with $\sum_j\theta_j\le2\pi$. The function $f(t)=1/(1-\cos(t/2))$ is strictly convex and decreasing on $(0,\pi]$. Thus
$$
D\ge\sum_j d_j f(\theta_j)\ge m f\left(\sum_j d_j\theta_j/m\right)\ge m f(2\pi/m).
$$
Equality forces all positive weights to be one and all angles equal. Conversely use the regular polygon there, with the two-site convention when $m=2$.

**A gap even with unboundedly many sites.** If the basis does not exist, the infimum in (4) is strictly higher at that fixed law. For an explicit estimate set $t_0=2\pi/m$, $\lambda=-f'(t_0)$ and
$$
c_*=\min\{\lambda t_0/2,\ f(t_0/2)-f(t_0)-\lambda t_0/2\}>0 .
$$
The gap is at least $c_* \sum_j d_j(1-d_j)$. Indeed expand $f$ around its tangent at $t_0$. For angles below $t_0/2$ the remainder alone contributes at least $c_*d_j$. For the other angles the unused linear term $\lambda\sum_j(1-d_j)\theta_j$ suffices. Here we used $\sum_j\theta_j\le 2\pi$.

To bound the sum, let $a$ be the largest size of a pairwise orthogonal family of the available binary directions and let $\delta$ be the smallest **positive** squared inner product between directions, including a direction with itself. These depend only on a finite alphabet and the law. Then
$$
\sum_j d_j(1-d_j)=\sum_{j\ne k} d_jd_k\langle q_j,q_k\rangle^2
\ge \delta (m^2/a-m).
$$
The identity uses $\operatorname{tr}(K^2)=m$. For the inequality, the ordered sum of $d_jd_k$ over orthogonal pairs is at most $m^2(1-1/a)$. If two positive weights are on nonorthogonal directions, move both weights to whichever direction has larger total weight of orthogonal neighbors. This cannot decrease that ordered sum. Repeat until the remaining directions are pairwise orthogonal, then use Cauchy–Schwarz. This auxiliary argument need not preserve $K$. Subtract at most $\sum_j d_j^2\le m$ for the diagonal. When $a<m$ the stated gap is positive.

## 4 · Which laws allow equality?

Write $k_j=|A_j|$. A basis forces
$$
p_j=\frac{k_j-1}{n-2}. \tag{5}
$$
In fact the square matrix with rows $\sqrt{\mu_i}(1,q_1(i),\ldots,q_m(i))$ has orthonormal columns and hence orthonormal rows. Since $q_j^2=1+\gamma_jq_j$ with $\gamma_j=(1-2p_j)/\sqrt{p_j(1-p_j)}$, its row norms give
$$
1/\mu_i=n+\sum_j\gamma_j q_j(i).
$$
Take the $\mu$ inner product with $q_j$. It gives $\sum_i q_j(i)=\gamma_j$, proving (5). In particular $2\le k_j\le n-2$.

**Uniform law.** Substituting $p_j=k_j/n$ gives $k_j=n/2$. The matrix before row scaling is then a sign matrix with orthogonal columns, a Hadamard matrix of order $n$. Conversely normalize the first column of such a matrix to one by row sign changes. The remaining columns supply the questions. This characterizes attainment, without any general existence assertion for Hadamard matrices. In particular $n=14$ is impossible. After the all-one column, the next two columns would have to exhibit each of the four sign patterns $14/4$ times.

**Choosing the law.** For every $n\ge4$ there is a simple choice that attains (4). Put $\beta=1/(n-2)$, assign one state mass $\beta^2$ and each other state mass $\beta(1-\beta)$. These masses sum to one. Each question accepts the first state and one distinct other state. Any two intersect in mass $\beta^2$, precisely the product of their individual probabilities. For three states a pair of independent nonconstant bits would require at least four states.

**A second construction.** In a projective plane of order $q\ge2$ take the $q^2+q+1$ points and one extra state. Give each point mass $1/(q+1)^2$ and the extra state mass $q/(q+1)^2$. Ask membership in each line. Every line has $q+1$ points and two lines meet in one point. This gives another basis. For $q=3$ there are **14 states** and 13 questions. Thus changing only the law allowed for the experiment can change whether the minimum is attainable. Over the field of three elements, take points to be one-dimensional subspaces of the three-dimensional vector space and lines to be kernels of nonzero linear forms up to scaling.

**A converse with prescribed set sizes.** Suppose all yes sets have size $k\ge3$. Then a basis requires
$$
n\le k(k-1)+2.
$$
At equality it is precisely the projective construction with $q=k-1$, up to relabeling. Here the orientations of the answers matter. To see this suppose $n\ge k(k-1)+2$ and write $p=(k-1)/(n-2)\le1/k$. Let $r_i$ count questions accepting $i$ and $t_{ih}$ count those accepting both $i,h$. The row norms and the off-diagonal row inner products give
$$
\frac1{\mu_i}=\frac{kp+(1-2p)r_i}{p(1-p)},\qquad
t_{ih}=p(r_i+r_h-k)\quad(i\ne h).
$$
Some $r_i<k$ since the mean is $mk/n$. For this $i$ we have $\mu_i>p/k\ge p^2$. Two questions cannot both accept it, so $r_i\le1$. All $r_i$ are congruent modulo the denominator $b$ of $p$ in lowest terms, by comparing the second equations with one common third index. Consequently $b$ divides $2r_i-k$. Since $b\ge k\ge3$, this forces $r_i=0,\ b=k,\ p=1/k$. Hence $n=k(k-1)+2$. Every other state has degree $k$ by the second equation with $i$. Each pair of remaining states lies on exactly one line. The first equation gives mass $1/k^2$ on each remaining state. Pairwise independence therefore gives one common point for each pair of lines. These are the projective plane parameters and incidences, with the extra state on no line. For nondegeneracy take two points of a line, a point outside it and a fourth point off the resulting three lines. The last choice is possible since $(k-2)^2>0$ points remain.

## 5 · A finite test for all laws at once

Fix one state, numbered zero, and complement each question if needed to exclude that state. We need $m$ distinct subsets of the remaining $m$ states, with $2\le k_j\le m-1$. There is **some** full-support law making these questions a basis if and only if
$$
\boxed{\sum_{j:\,a,b\in A_j}\frac1{(k_j-1)(m-k_j)}
       \quad\text{is constant over all distinct }a,b\ne0.} \tag{6}
$$
The law, when it exists, is unique for those questions.

To check this, form the rows $v_i=(1,q_1(i),\ldots,q_m(i))$ using the prescribed probabilities (5). Put $C=1+\sum_j p_j/(1-p_j)$. Pairwise orthogonality of rows is equivalent to
$$
\sum_{j:a\in A_j}\frac1{1-p_j}=C,\qquad
\sum_{j:a,b\in A_j}\frac1{p_j(1-p_j)}=C
$$
for nonzero states and distinct pairs, respectively. The first equations come from row zero. In (6) the common sum multiplied by $(m-1)^2$ must be $C$, since averaging the second left side over all pairs gives
$$
\sum_j \frac{k_j}{m(1-p_j)}=C .
$$
Summing the second equations over $b\ne0,a$ gives the first equations using $k_j-1=(m-1)p_j$. For the converse normalize the mutually orthogonal rows. Then $\mu_i=1/\|v_i\|^2$ is a probability law by the first column norm. Orthogonality to that column gives the prescribed yes probabilities. Orthogonality between the other columns gives independence for each pair.

[The script](../../diagnostics/curvature87.py) clears the denominators in (6). From every column of pair incidences subtract its entry on the first pair and multiply by the cleared weight. A selection works if the resulting integer vectors sum to zero. Pack a vector as a signed sum of powers of a radix larger than $m$ times the largest cleared weight. A zero sum then forces every coordinate sum to vanish, successively reducing modulo the radix. We split the ordered selection after $\lfloor m/2\rfloor$ entries, matching opposite partial sums and enforcing that every prefix index precedes every suffix index. Every valid family occurs once. Finally the actual marginal probabilities, pair independences and row identities are checked with rational numbers.

| States | Eligible families before testing | Attaining families | Distinct probability lists up to relabeling |
|---:|---:|---:|---:|
| 4 | 1 | 1 | 1 |
| 5 | 210 | 5 | 1 |
| 6 | 53,130 | 6 | 1 |
| 7 | 32,468,436 | 7 | 1 |
| 8 | 56,017,460,733 | 278 | 3 |

States are labeled. Question order and exchange of yes and no are ignored. At eight states, 30 families have the uniform law, 240 have seven masses $1/9$ and one $2/9$, and eight have one mass $1/36$ and seven $5/36$. This classification is a finite computation. It does not assert that these constructions exhaust all larger sizes.

**Scope.** The measurements in (1) take a second difference of fixed-law prices. Preserving that quadratic form need not preserve finite entropy changes. The equality criterion requires additive geometry, one site per binary question and a common adjustment. It does not weaken the V86 lower bounds for separate fits.
