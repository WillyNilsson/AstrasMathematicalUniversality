# V87 · First-order losses at arbitrary cut ranks

DERIVATIVE-087. A supplement to FLAGS-087. Proof draft for independent review. We use the optimizations and comparison in [global.md](global.md). The determinant formula in [determinants.md](determinants.md) concerns balanced site matrices. Here the probabilities may be unequal or irrational. The result expresses the derivative by fixed determinant polynomials at the sites and shows that a fixed integer tensor on a line has nonzero losses at only finitely many primes.

## 1 · Statement

Use a nonzero integer tensor on an ordered line with at least two sites. Fix any minimizing rational bases $b_{ji}$ and real lists $F_j,G_j$ of [global.md, (1)–(2)](global.md), with probabilities $q_{ji}$ proportional to $\exp((F_{ji}-G_{ji})/\ell_j)$ on each bond. Write $H_*$ for the geometric value. On each bond use two orders from §4 of that proof.

* $\mathcal A$ orders decreasing $F$, then decreasing $G$.
* $\mathcal B$ orders decreasing $G$, then decreasing $F$.

Break any remaining ties by index. Fix a prime $p$ and use $\nu=\nu_p$, with $\nu(p)=1$. Take any feasible pair of split additive norms $f_j,g_j$ on each rational bond space, in **valuation units**, as in [line.md, (2)](line.md). Thus every site map takes its input with weight $g_{j+1}$ to an output of weight at least as large under $f_j$. The two exterior scalar spaces have weight $\nu$. For any such norm $f$ put

$$
d_i(f,\mathcal A)=
\sup_{z\in\operatorname{span}_{\mathbb Q}\{b_k:k\text{ precedes }i\text{ in }\mathcal A\}} f(b_i+z).
$$

Define $d_i(g,\mathcal B)$ in the same way. These are the weights on the successive quotient lines. Set

$$
J_p(f,g)=(\log p)\sum_{j,i}q_{ji}
\bigl(d_i(g_j,\mathcal B_j)-d_i(f_j,\mathcal A_j)\bigr).
$$

**Proposed formula.** For the positive-scale minimum $P_{p,\lambda}$ of [line.md](line.md),

$$
\boxed{\displaystyle
D_p(T)=\lim_{\lambda\downarrow0}\frac{H_*-P_{p,\lambda}(T)}{\lambda}
=\sup_{\lambda>0}\frac{H_*-P_{p,\lambda}(T)}{\lambda}
=\max_{f,g\ {\rm feasible}}J_p(f,g).}
\tag{1}
$$

The maximum can be realized by norms with integer weights. At each fixed prime,

$$
H_*-P_{p,\lambda}(T)=\lambda D_p(T)+O_{T,p}(\lambda^2)
\quad(\lambda\downarrow0).
\tag{2}
$$

For all but finitely many primes, $P_{p,\lambda}(T)=H_*$ for **every** $\lambda>0$. Thus the left side in [global.md, (3)](global.md) can be replaced by $\sum_p D_p(T)$ with the same upper bounds. The choice of geometric minimizer in (1) cannot affect the answer.

## 2 · Identifying the supremum

For every feasible pair, inequality (7) of [global.md](global.md) bounds its weighted sum of relative weights from above by $J_p(f,g)$ in log units. The log-sum inequality therefore bounds the cost of this pair from below by $H_*-\lambda J_p(f,g)$. Minimizing the cost gives

$$
\frac{H_*-P_{p,\lambda}(T)}{\lambda}\le \sup_{f,g}J_p(f,g).
\tag{3}
$$

For the opposite bound, fix **one** feasible pair. We construct a family of trials. Suppress the bond index. Take splitting bases $u_i$ for $f$ and $v_i$ for $g$ of the form $b_i$ plus earlier vectors in their respective orders $\mathcal A,\mathcal B$. Put $a_i=f(u_i)$ and $d_i=g(v_i)$. These realize the indicated quotient weights. Indeed, the values in each coset are bounded above by comparison with the ordinary coordinate valuation and lie in a finite union of translates of $\mathbb Z$. A maximal lift splits off its line from the preceding span by the ultrametric inequality and maximality. Induct along each flag.

Set $\theta=\lambda\log p$. On the respective splitting bases take new weights

$$
f^\theta(u_i)=F_i/\theta+a_i,\qquad
g^\theta(v_i)=G_i/\theta+d_i.
$$

These trials are feasible. In the adapted bases each site map still sends inputs with $G\ge c$ into outputs with $F\ge c$ for all $c$. Thus for every nonzero entry the change in its slack is nonnegative. Simultaneous splitting on a bond is available by [line.md, §2](line.md).

Let $U,V$ have columns $u_i,v_i$ in the basis $b$. Write $\gamma_i(\theta)$ for the relative weights $\theta(f^\theta-g^\theta)$ in a simultaneous splitting, sorted decreasingly. By the exterior-power calculation in [global.md, §2](global.md), the first $k$ sum to the maximum over nonzero $k$ by $k$ minors of

$$
 F(I)-G(J)+\theta\bigl(a(I)-d(J)-\nu(\det (V^{-1}U)_{J,I})\bigr).
\tag{4}
$$

Here $I$ indexes the columns and $J$ the rows, and a list evaluated on a set denotes its sum there. Each such maximum is piecewise affine with finitely many pieces. At zero its value is the sum of the $k$ largest $F_i-G_i$. This is the same exterior-power calculation with trivial valuation, since $U,V$ preserve their respective flags. In particular every $\gamma_i(\theta)$ differs from its limiting value by $O(\theta)$.

Consider $k$ at a strict drop in the sorted $q$, including $k$ equal to the full dimension with a trailing zero. Let $R$ be the set of the $k$ largest probabilities. The unique maximizing pair at zero in (4) is $I=J=R$, and its minor is one. To see this, every nonzero Cauchy–Binet contribution through $K$ satisfies

$$
F(I)\le F(K),\qquad G(J)\ge G(K),\qquad
(F-G)(K)\le(F-G)(R).
$$

The first two inequalities follow by matching rows to columns in nonzero terms of the two triangular minors. Equality throughout forces $K=R$. Then the matches in $U_{R,I}$ have equal $F$. Within an $F$ tie an earlier row has greater or equal $G$, hence **smaller or equal** probability than its matched column. Since every row lies in $R$, the strict gap forces $I=R$. In $(V^{-1})_{J,R}$ the matches have equal $G$, and earlier rows have greater or equal $F$, hence **larger or equal** probability. This forces $J=R$. For this principal minor the only contribution comes through $R$, and both triangular principal determinants are one.

Consequently the change in the first $k$ sum at every strict gap is exactly $\theta(a(R)-d(R))$ for sufficiently small $\theta>0$. Taylor expansion of $\ell\log\sum_i\exp(\gamma_i/\ell)$ has linear part weighted by $q^\downarrow$. By summation by parts only these strict gaps enter, with coefficients $q_k^\downarrow-q_{k+1}^\downarrow$. Thus the change on the bond is

$$
\theta\sum_i q_i(a_i-d_i)+O_{f,g}(\theta^2).
$$

Summing proves that the trial has cost $H_*-\lambda J_p(f,g)+O_{f,g}(\lambda^2)$. The lower limit of the normalized loss is at least $J_p(f,g)$ for each fixed pair. The comparison [global.md, (3)](global.md) bounds it by a finite constant. The determinant argument in §3 below also bounds the supremum of the scores directly. Together with (3), this proves (1) with a supremum in place of the maximum. No uniform error in the choice of norms is needed.

## 3 · Fixed determinants for all primes

We can compute the supremum in (1) using a finite family of rational determinant polynomials independent of the prime. For a nonzero polynomial $\Psi$ over $\mathbb Q$ let $\operatorname{cont}(\Psi)$ be its positive rational content. Clear denominators, take the gcd of the integer coefficients and divide by the clearing factor. Its valuation at $p$ is the minimum coefficient valuation. Results for different blocks may individually have either sign after taking logarithms.

**Separating the levels.** At each site take the matched levels of [global.md, §4](global.md). At level $c$ the output rows have $F_i=c$ and the input columns have $G_h=c$. Denote this block of the site matrices by $N_a$, its row and column probabilities by $q,s$, and their common mass by $\rho>0$. Use the inherited orders, so $q$ is increasing and $s$ decreasing. The weighted zero-pair condition for this block in characteristic zero has bound $\rho$.

The objective in units of $\log p$ separates as the sum over all these blocks of

$$
\sum_h s_h d_h(g)-\sum_i q_i d_i(f).
\tag{5}
$$

The outer scalar increments vanish. Any feasible pair induces feasible norms on these subquotients, and their successive increments agree with those in the full flags. Below we combine blockwise maximizing norms by separating their levels.

**A rational decomposition.** In each block consider probability lists $x,y$ of the two respective sizes. Require $x$ to be increasing, $y$ decreasing, in both cases allowing ties. Impose all the finitely many inequalities

$$
x(I)+y(J)\le1 \qquad
\text{whenever } q(I)+s(J)\le \rho,
$$

where $I,J$ range over all subsets of rows and columns. Require all coordinates to be at least a small positive rational number strictly below the smallest coordinate of $(q/\rho,s/\rho)$. This gives a compact rational polytope containing that pair. Write

$$
(q/\rho,s/\rho)=\sum_\alpha \beta_\alpha (x^\alpha,y^\alpha)
$$

as a convex combination of rational points in this polytope, for instance its vertices. If the pair is rational one point suffices.

This choice has a useful uniformity. **Any** matrix list over **any** field obeying the weighted zero-pair condition with $q,s,\rho$ also obeys it with $x^\alpha,y^\alpha,1$ for every $\alpha$. Indeed for a zero pair choose coordinate bases $I,J$ realizing its two minimum masses for $q,s$. The minimum masses for $x^\alpha,y^\alpha$ sum to at most $x^\alpha(I)+y^\alpha(J)\le1$.

**The polynomials.** For one $\alpha$ write $x^\alpha_i=n_i/D$, $y^\alpha_h=m_h/D$ with positive integer counts of total $D$ on each side. Take $t\ge\max(1,D-1)$. For separate matrices $X_a$ of indeterminates of size $t\max n_i$ by $t\max m_h$, put

$$
\Psi_\alpha(N)=
\det\left[\sum_a N_a\otimes X_a\right]_{\rm selected}.
$$

Select the rows $(i,b,u)$ with $b\le n_i$, $1\le u\le t$, and the analogous columns with $b\le m_h$, numbering slots from one. The determinant has size $Dt$. By [line.md, §5](line.md) the replicated space of size $D$ has no shrunk subspace. The size bound in [determinants.md, §2](determinants.md) therefore guarantees nonvanishing for this $t$ over the algebraic closure, including in positive characteristic whenever the weighted condition holds there. In particular these are nonzero rational polynomials for the original blocks. Write $D_\alpha,t_\alpha$ when the choice varies.

**Claim.** The maximum of (5) over feasible norms for this block is

$$
\rho\sum_\alpha
 \frac{\beta_\alpha}{D_\alpha t_\alpha}
 \nu_p\bigl(\operatorname{cont}(\Psi_\alpha(N))\bigr).
\tag{6}
$$

Start with invertible upper triangular rational matrices $C,D'$ in the row and column orders such that $B_a=C N_a D'$ is integral at $p$ for every $a$. Such choices exist by clearing denominators. They give a feasible model
$f(y)=\nu_{\min}(Cy)$, $g(x)=\nu_{\min}((D')^{-1}x)$, where $\nu_{\min}$ is the minimum coordinate valuation. Its score is

$$
-\sum_i q_i\nu(C_{ii})-\sum_h s_h\nu(D'_{hh}).
\tag{7}
$$

At any slot the selected rows are a suffix in their order, and the selected columns are a prefix in theirs. Upper triangular left multiplication uses only selected rows to produce the selected rows, and upper triangular right multiplication uses only selected columns to produce the selected columns. Taking the two restricted triangular determinants gives

$$
\Psi_\alpha(B)=\Psi_\alpha(N)
  \prod_i C_{ii}^{t n_i}\prod_h (D'_{hh})^{t m_h}.
\tag{8}
$$

Since $\Psi_\alpha(B)$ is integral, taking minimum coefficient valuations, dividing by $Dt$ and averaging with weights $\rho\beta_\alpha$ bounds (7) by (6).

The same upper bound holds for real split norms. In adapted unitriangular bases $U,V$ as in §2 let their weights be $a_i,d_h$. Then $\nu((U^{-1}N_aV)_{ih})+a_i-d_h\ge0$. For any $0\le z<1$ round both lists by taking $\lfloor a_i+z\rfloor,\lfloor d_h+z\rfloor$. Integrality of $\nu$ on rational entries preserves every inequality. These choices give triangular models with
$$
C=\operatorname{diag}(p^{\lfloor a_i+z\rfloor})U^{-1},\qquad
D'=V\operatorname{diag}(p^{-\lfloor d_h+z\rfloor}).
$$
Averaging their scores over $z$ recovers (5), proving the upper bound.

**Attainment.** Improve the triangular model until the reductions of the $B_a$ satisfy $q_{\min}(U)+s_{\min}(V)\le\rho$ for all zero pairs over $\overline{\mathbb F}_p$. If the condition fails, choose a violating pair over $\mathbb F_p$ by the maximizing-pair and Frobenius argument in [line.md, §3](line.md). Pivot the row tests from the beginning of their increasing order and the column tests from the end of their decreasing order. Their pivot sets $I,J$ have minimum masses. Hence upper unitriangular operations lift the tests to a block $I\times J$ zero modulo $p$. Each pivot row receives later rows and each pivot column receives earlier columns. Divide these rows by $p$ and multiply the columns outside $J$ by $p$. The model remains integral and the score increases by $q(I)+s(J)-\rho>0$. The possible positive increases form a finite set even for irrational probabilities, so the bound (6) forces termination.

For the terminal model, each rational component satisfies the weighted condition after reduction by the uniformity above. Therefore $\Psi_\alpha(B)$ has a unit coefficient for every $\alpha$ by the same replication and size theorems over $\overline{\mathbb F}_p$. Equality now holds in the valuation bound from (8). This proves (6).

**Combining the models.** At an exterior scalar block multiply $C$ by a scalar and $D'$ by its inverse to put the exterior matrix equal to one. Equal masses preserve (7). The exterior site has just its level zero by positivity of the probabilities and matching of masses. At an interior site take direct sums of the models and add the same integer to both sets of weights at a given level. Choose these integers strictly increasing with the level, with sufficiently large gaps. Each block off the matched levels then satisfies the site inequalities because only $F>G$ can occur there. These shifts preserve (5), and the flags concatenate. All the site choices coexist because $f_j$ and $g_j$ describe separate norms on a bond. This proves attainment with integer weights in (1). Applying the fixed-pair expansion of §2 to a maximizer and using (3) gives (2).

## 4 · Good reduction and the sum over primes

The same finite list of nonzero rational contents works at all primes. Outside the prime divisors of their numerators and denominators, (6) gives $D_p(T)=0$. Nonnegativity of the losses and (1) give $P_{p,\lambda}(T)=H_*$ there for every $\lambda>0$. The rational product formula gives

$$
\boxed{\displaystyle
\sum_p D_p(T)=
\sum_{\rm blocks}\rho
   \sum_\alpha \frac{\beta_\alpha}{D_\alpha t_\alpha}
   \log\operatorname{cont}\bigl(\Psi_\alpha(N)\bigr).}
\tag{9}
$$

The inner data are chosen separately for each block. This expression satisfies the two upper bounds in [global.md, (3)](global.md). In the balanced case take all geometric weights zero. Then each site has one block with uniform probabilities. Choose $D$ as the common multiple in [determinants.md](determinants.md) and take a common $t$. All copy numbers at each end of a block are equal, so the selected determinants are full determinants. Their product is exactly the polynomial of that proof. Thus (9) specializes to its normalized log content.

For a tensor integral over a number field take the fractional ideal generated by the coefficients in place of rational content. With $\nu_v(\pi_v)=1$, use $\pi_v$ in the triangular changes and $(\log p)/e_v$ in the local score. In (9) the left side becomes $\sum_{v\ {\rm finite}}n_vD_v(T)$ and each log content on the right becomes $[K:\mathbb Q]^{-1}$ times the log absolute ideal norm. Indeed $n_v/e_v$ is the residue degree divided by $[K:\mathbb Q]$.

**Uniformity in the positions.** For a fixed integer array one finite exceptional set suffices for *all* collinear placements of its legs, including coincidences. To see this in the determinant argument, allow zero coordinates in the rational polytope of §3 by omitting the auxiliary strictly positive lower bound. Before applying replication for a vertex, delete rows and columns of zero mass. A zero pair on the smaller list extends by zeros and no deleted coordinate can occur in a coordinate basis of the extended test space. Hence the same weighted condition holds. Formula (8) still holds, since at every slot the selected rows are a suffix and the selected columns a prefix.

There are only finitely many ordered groupings of the original legs. For each grouping take a fixed rational minimal matrix product and retain one rational choice of bond bases for each realizable zero pattern. This suffices for every choice of lengths, since the geometric constraints depend on the entries only through the pattern. Among those finitely many presentations there are finitely many matched submatrices and orders. Each probability polytope depends only on the list of true subset inequalities and those orders, so only finitely many rational vertices occur. For each vertex choose its least common denominator and take the smallest amplification guaranteed in §3. Hence finitely many nonzero rational contents suffice throughout. Their numerators and denominators supply the claimed exceptional set. For the one-site grouping use the gcd of the integer entries. This argument gives no bound independent of the array.

## 5 · Checks

**An unequal direct sum.** Place a size-four wire on $[0,1]$ with scalar $c$ and a size-one wire on $[1,2]$ with scalar $d$, for positive integers $c,d$. Take the direct sum on all three points. The exterior site maps are identities, and the five middle slices are $cE_{i1}$ for $1\le i\le4$ and $dE_{52}$. At the first bond take $G_1=0$ and $F_1=(-\log2,-\log2,-\log2,-\log2,0)$. At the second take $F_2=0$ and $G_2=(-\log2,0)$. These feasible lists give $2\log3$, the exact geometric price by the direct sum rule. The two middle levels have masses $2/3,1/3$. Clearing their rows by $1/c$ and $1/d$ gives elementary slices satisfying the weighted zero-pair condition at every prime. The endpoint blocks already satisfy that condition. Formula (1) gives

$$
D_p=(\log p)(2\nu_p(c)+\nu_p(d))/3.
$$

The direct sum rule gives precisely this loss to first order from the exact price
$$
2\log\bigl(2p^{-\lambda\nu_p(c)/2}+p^{-\lambda\nu_p(d)/2}\bigr).
$$

**An irrational mixture within a single level.** Take five sites $0,1,2,3,4$. On the whole set form a direct sum of the scalar $c$ and the scalar $d$ times two independent size-two wires on $[0,1]$ and $[3,4]$, where $c,d$ are positive integers. The direct sum rule gives
$$
P_{p,\lambda}=4\log\bigl(p^{-\lambda\nu_p(c)/4}
                +\sqrt2\,p^{-\lambda\nu_p(d)/4}\bigr).
$$
Hence $H_*=4\log(1+\sqrt2)$ and $D_p=(\log p)(w\nu_p(c)+(1-w)\nu_p(d))$, where $w=1/(1+\sqrt2)$.

Here are the same numbers from the fixed determinants. The four bond dimensions are $3,2,2,3$. In the scalar branch take all geometric weights zero. In the two-wire branch set
$$
F_1=G_2=-\tfrac12\log2,\quad F_2=G_3=0,\quad
F_3=G_4=\tfrac12\log2,\qquad G_1=F_4=0.
$$
This means constant weights on the indicated branch, which has dimensions $2,1,1,2$. Every transition is tight and all four partition sums equal $1+\sqrt2$, proving optimality. The exterior sites and the two neighbors of the middle have elementary slices already satisfying the weighted condition modulo every prime.

At the middle site there is just one matched level. In the specified orders the two slices are $cE_{12}$ and $dE_{21}$ with row probabilities $(w,1-w)$ and column probabilities $(1-w,w)$. The rational component with $w'=1/3$ has row counts $(1,2)$ and column counts $(2,1)$. Take $D=3,t=2$. Permuting the columns gives two diagonal blocks, a size-two matrix of variables times $c$ and a size-four matrix of variables times $d$. Thus the content is $c^2 d^4$. At $w'=1/2$ take $D=2,t=1$ and the content is $cd$. Both components obey every required subset inequality, since the low mass plus itself is at most one and the mixed sums are one. Use the convex combination $w=\beta/3+(1-\beta)/2$ with $\beta=3-6w$. Formula (9) gives
$$
\beta\,\frac{\log(c^2d^4)}6+(1-\beta)\,\frac{\log(cd)}2
=w\log c+(1-w)\log d,
$$
as predicted. The unweighted middle determinant alone would instead assign equal masses to the two coefficients.

**The pencils in [witnesses.md, §B](witnesses.md).** Use zero geometric weights and uniform probabilities. For $A_b$ take $C=\operatorname{diag}(1,1,b)$ and $D'=\operatorname{diag}(1,1/b,1/b)$ at the middle site. This gives $A_1$. For $B_b$ use identity changes. Both resulting pencils have an invertible substitution modulo every prime. Their scores give losses $(\log p)\nu_p(b)/3$ and zero, respectively, in agreement with the determinant calculation.
