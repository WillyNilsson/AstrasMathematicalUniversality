# Version 23 · How fast can the price of a short design grow?

Research draft for independent review. The cofactor estimate and its application are proposed arguments. The polynomial section rederives classical results. No priority or Lean verification claim.

## 1. What is being compared?

We observe real linear functionals of an unknown real vector. Each scalar reply may be perturbed by an adversarial error of absolute value at most ε. A design is a set of allowed rows. The target is a single linear functional t. Write m for the minimum number of rows spanning t and F for the worst absolute error divided by ε, with ε positive. We compare the smallest attainable factor at budget m with the unrestricted factor. All budgets are deterministic and worst case.

For a fixed finite set S the optimal factor is

$$F(S)=\min_{\sum_{a\in S} c_a a=t}\sum_{a\in S}|c_a|
=\sup_{v:\ |av|\le1\ (a\in S)} tv.$$

An empty minimum is infinite. The equality is finite-dimensional linear programming duality, by splitting coefficients into positive and negative parts. The upper bound uses the linear reconstruction. Inputs $\pm\epsilon v$ can both give zero replies, proving the lower bound even for nonlinear estimators. For adaptive choices use the transcript of zero replies. For a finite menu the same proof works in the split model of §3 by centering at a sufficiently large baseline. Choose one direction per possible subset in advance and use arbitrarily large finite witnesses on nonspanning subsets.

Thus the budget problem is sparsity-constrained coefficient minimization. A lower bound comes from a single direction that keeps all responses small. A matching formula gives a certificate of optimality. When the bound is attained, every row with a nonzero coefficient must saturate the direction, with the appropriate sign. This is the equality case of the triangle inequality.

**Why structural assumptions matter.** Even unit rows in dimension four allow arbitrary loss at fixed m=2. Target the first coordinate. Use two rows $\delta e_1\pm\sqrt{1-\delta^2}e_2$, with $0<\delta<1/2$, and three rows $e_1/2+(\sqrt3/2)u_i$ where the $u_i$ are unit vectors forming a centered equilateral triangle in the last two coordinates. Only the first pair spans the target among pairs, with factor $1/\delta$. The triple has factor 2 by averaging and rescaling, and $2e_1$ certifies optimality. Any useful uniform bound needs more than dimension and row norms.

## 2. ENVELOPE-023 · A bound from ordered rows

Choose m independent rows spanning a coordinate target. Keep the target column and m−1 other columns making a nonsingular square matrix Q. This is possible since the target column is nonzero and the matrix of rows has full row rank. Permute the target column to the end. Write A for the other columns and $\Delta=|\det Q|$.

**Claim.** Order the m−1 ordinary coordinates. Put $u_0=0$ and use $u_i$ for their unit rows. Suppose each row of A is a convex combination of rows

$$p u_i-u_j,\qquad p\ge2,$$

with a common real p, and $i<j$ whenever both indices are nonzero. Then the reconstruction factor satisfies

$$F\le \frac{2p}{p-1}\,\frac{p^{m-1}}{\Delta}.$$

This relates budget, the ordered coefficient structure and the volume of a retained minor. Integral nonsingular Q has $\Delta\ge1$. For several possible minors one may use the largest determinant satisfying the hypothesis.

**Proof.** Let c be the vector of signed maximal minors of A obtained by deleting one row at a time, with signs for expansion in the last column. Then $c^TA=0$ and Cramer's rule gives $F=\|c\|_1/\Delta$. Each minor is affine in each row separately, including the omitted row where it is constant. By independently drawing one term per row, c is the mean of the resulting cofactor vectors. It suffices to bound their norms.

Fix a realization. For each distinct nonzero first index choose one pivot row with that index. Let r count pivots and $k=m-r\ge1$ count extra rows. Reorder pivot rows and their columns in increasing order. The pivot block is triangular with diagonal p.

Deleting any extra row gives a determinant bounded by $p^r$ in magnitude. To see this, eliminate pivot coordinates by substituting $u_i=u_j/p$ according to their pivot rows, in the quotient by those rows. This terminates by the ordering, sending each unit to zero or a multiple in [0,1] of a remaining unit. For an extra row with nonzero first index i, subtract its pivot row first, leaving a difference of two units. Rows with zero first index already have this form using the zero unit. After substitution, each remaining row is a difference of two scaled units. Each is a convex combination of differences of units or zero, by independently retaining each unit with probability its scale. Every square matrix of such unscaled differences has determinant 0 or ±1. Expand along a row of support at most one, or use zero row sums when none exists. Multilinearity bounds the residual determinant by 1, including the empty determinant.

Let P and E be the sums of absolute cofactors on pivot and extra rows respectively. We have $E\le k p^r$. In $c^TA=0$, the leading pivot terms have norm pP since their indices are distinct. All negative terms together have norm at most P+E, and the leading extra terms at most pE. Hence

$$pP\le P+(p+1)E,\qquad P+E\le\frac{2p}{p-1}k p^r.$$

Finally $k\le2^{k-1}\le p^{k-1}$, proving the result after averaging. The argument does not require the realized matrices to have full rank.

## 3. DEPTH-023 · Subpolynomial upper bound for the relative penalty

As in v22, a known nonnegative vector is split into unrestricted nonnegative real weights X and Y on lengths 1 through B. Set $T(j)=\sum_k X_k\min(k,j)$. Query $K(a,b)=T(a)+T(b)-T(a+b)$ for positive integer a,b with $a+b\le B+d$, where $1\le d\le B$. Clip indices at B. Target T(B). Use T(1) through T(B) as independent linear coordinates around a large baseline. The inverse takes first differences followed by differences of adjacent slopes, with T(0)=0 and terminal slope zero. Perturb X and compensate in Y to preserve the known sum.

Write $q=\lceil B/d\rceil$, m for the exact minimum budget, $F_m$ for its optimal factor, $F_*$ for unrestricted, and $R=F_m/F_*$. All minimum spanning sets are independent. In §2 each projected ordinary row is the average of $2u_a-u_{\min(a+b,B)}$ and $2u_b-u_{\min(a+b,B)}$, with missing or target coordinates replaced by zero. The order condition holds and Q is integral. Thus

$$F_m\le 2^{m+1}.$$

This applies even to the worst minimum-size spanning set. The direction $v_j=2j/d-1$ on the first B coordinates gives replies $2(a+b-B)_+/d-1$ of magnitude at most one. Therefore

$$1\le R\le\frac{2^{m+1}}{2B/d-1}.$$

For q at least 2, putting $s=m-1-\lceil\log_2 q\rceil$ gives $R\le16\cdot2^s$ using $2B/d-1\ge q/2$. Consequently unbounded relative loss would require unbounded excess over the logarithmic budget. This is a necessary condition only.

**Eliminating m.** Read $T(d)=K(d,B)$ and use any increasing addition chain to q, recovering $T((i+j)d)$ from two previous values and one comparison. The cap allows the last sum since $qd<B+d$. Here is an elementary count. For large q put $L=\lfloor\log_2 q\rfloor+1$ and $b=\lfloor(\log_2 L)/2\rfloor$. Precompute all positive integers below $2^b$ by increments. Scan the base-$2^b$ digits from the leading digit, performing b doublings and at most one digit addition per subsequent digit. Reuse any previously computed values. All intermediate indices stay at most q. This costs at most

$$m\le 1+2^b+L+L/b.$$

Since $2^b\le\sqrt L$, the relative bound becomes

$$R\le \exp\!\left(O\!\left(\frac{\log q}{\log\log q}\right)\right)=q^{o(1)}.$$

Equivalently, for every fixed positive α the ratio is eventually smaller than $q^\alpha$, uniformly in B and d. **This leaves open whether R is bounded.** The factor at minimum budget can still be large in absolute terms. V22's fixed-d family has relative loss tending to 16/15, consistent with this result. The estimate here does not require the sharper unrestricted formula of v20 or the rigidity statement of v22.

## 4. MARKOV-023 · An external test in polynomial approximation

We now derive the classical sharp Markov inequality for real polynomials P of degree at most n, $n\ge1$,

$$\max_{[-1,1]}|P'|\le n^2\max_{[-1,1]}|P|.$$

The point of the test is to see which pieces follow from measurement design and which need specific polynomial facts. The endpoint case is exactly a minimum-query and minimum-error problem. The interior needs an additional oscillation argument. The following is a rederivation of known mathematics.

### The certificate and the shortest design

Measure P at points of the interval. Target $P'(1)$. The Chebyshev polynomial $T_n(\cos\theta)=\cos(n\theta)$, unrelated to the length coordinates above, has norm 1 and $T_n'(1)=n^2$ by taking the limit of $n\sin(n\theta)/\sin\theta$. It is a polynomial by the cosine recurrence. Thus no design can beat factor $n^2$. The saturation rule in §1 suggests measuring at exactly the points $x_j=\cos(j\pi/n)$, $0\le j\le n$.

Let $L_j$ be the Lagrange basis at these nodes. Then $P'(1)=\sum_j L_j'(1)P(x_j)$. For j positive, differentiating the factor $x-1$ leaves positive numerator factors at 1, while the denominator has sign $(-1)^j$. For j zero, $L_0'(1)=\sum_{i>0}1/(1-x_i)>0$. Thus

$$\sum_j|L_j'(1)|=\sum_j(-1)^j L_j'(1)=T_n'(1)=n^2.$$

This gives both the sharp endpoint inequality and optimal noise factor. To see why n+1 distinct samples are necessary, observe that the product of $x-y$ over the sampled points y vanishes there and has positive derivative at 1, whether 1 is included or all points are smaller. For the empty set use P(x)=x. This also applies along the adaptive zero transcript. Among fixed sets of n+1 distinct points, only the stated set attains the optimal factor. Indeed every coefficient is necessary, so all samples must be saturation points of $T_n$, and these are precisely the n+1 listed nodes.

### Extending the certificate near the endpoints

Normalize $\|P\|_\infty\le1$. For $x\in[c,1]$, $c=\cos(\pi/(2n))$, the same signs $(-1)^j L_j'(x)\ge0$ hold. The j=0 case follows by differentiating its positive product. For j positive the numerator is $(x-1)\prod_{i>0,i\ne j}(x-x_i)$, so it suffices to check

$$(1-x)\sum_{i>0,i\ne j}\frac1{x-x_i}\le1.$$

Each summand after multiplication decreases with x. At c the largest sum omits $x_n=-1$. The product over the remaining interior nodes is proportional to $U(x)=\sin(n\theta)/\sin\theta$, $x=\cos\theta$, by its recurrence, degree and roots. At c logarithmic differentiation gives $U'(c)/U(c)=c/(1-c^2)$. The bound follows from $c/(1+c)\le1$. This includes the empty product for n=1.

Consequently $|P'(x)|\le T_n'(x)\le n^2$ there, using $|\sin(n\theta)|\le n|\sin\theta|$ by induction. Reflection covers the other endpoint.

### The interior

Set $f(\theta)=P(\cos\theta)$, a real trigonometric polynomial of degree at most n. We show $|f'|\le n$. Otherwise fix a point t with $|f'(t)|>n$ and choose a sinusoid $g(\theta)=A\cos(n\theta+\phi)$ with $1<A<|f'(t)|/n$, matching the value of f and the sign of its derivative there. Its derivative magnitude is smaller. At the 2n successive extrema of g in a period, f−g has strict alternating signs. In the interval containing the matching point, f−g crosses there in the direction opposite to that required by the endpoint signs, forcing two additional distinct zeros. This gives at least 2n+2 zeros in one period. Multiplication by $e^{in\theta}$ turns f−g into a nonzero polynomial in $e^{i\theta}$ of degree at most 2n, a contradiction.

For $|x|\le c$ this gives $|P'(x)|\le n/\sqrt{1-x^2}\le n^2$, since $\sin(\pi/(2n))\ge1/n$ by concavity. Together the regions prove the sharp inequality, with equality at the Chebyshev endpoint.

The proof gives a simultaneous efficiency and stability optimum for endpoint differentiation. It does not assert that a single noisy sample set attains the same bound for the whole derivative function. The Chebyshev witness and trigonometric argument are specific inputs. No automatic discovery of the classical theorem is claimed.

## 5. Checks and open tests

Run `python3 diagnostics/envelope.py`. Exact integer elimination checks distinct ordered rows for p=2,3 through m=5 and small depth subsets with a fixed projection through B=6. Projected depth subsets need not span, so the script checks reconstruction lower bounds only when the coefficients actually recover the target. For degrees 1 through 24, direct Lagrange differentiation at 41 points per degree in the outer region checks signs, norms and monomial reproduction to absolute tolerance $10^{-9}$. These finite tests establish no asymptotic or continuous claim.

Review the projected-minor argument first, especially extra rows with zero first index and the norm estimate after averaging. A sharper depth bound would need to control the coefficient sum relative to B/d when m exceeds the logarithmic lower bound by a growing amount. The current proof pays exponentially for that excess.
