# Version 25 · A common worst reply and a depth bound from binary blocks

Proof drafts for independent review. This note uses standard optimal recovery and finite-dimensional duality. It makes no claim of novelty or Lean verification.

## 1. RADIUS-025 · A common center for ambiguity

Suppose the unknown x lies in a real vector space, the target t is real linear, and each allowed sensor i gives a vector reply in a normed space with

$$\|y_i-f_i(x)\|\le\epsilon_i.$$

Errors are adversarial, the budget counts scalar or vector sensor calls as specified by the menu, and strategies are deterministic. For a finite set S let $C_S(y)$ denote all inputs consistent with replies y. On a nonempty fiber the optimal scalar error is half the diameter of $t(C_S(y))$, by taking the midpoint of its supremum and infimum. Allow infinite error. In particular the worst error for S is

$$\frac12\sup\{|t(x)-t(x')|:\ \|f_i(x)-f_i(x')\|\le2\epsilon_i\quad(i\in S)\}.$$

Indeed a pair satisfying these inequalities shares the coordinatewise midpoint reply. This identity alone concerns fixed designs.

**Sufficient condition for adaptive equality.** Suppose each sensor has a fixed reply $y_i^0$ whose feasible set $D_i$ is symmetric about zero, and

$$\|f_i(x)-f_i(x')\|\le2\epsilon_i\quad\Longrightarrow\quad (x-x')/2\in D_i.$$

Then the minimax error with at most k calls is exactly

$$E_k(t)=\inf_{|S|\le k}\ \sup_{v\in\bigcap_{i\in S}D_i}|t(v)|.$$

For a fixed set the half-difference condition bounds the diameter from above. Conversely feed the fixed replies to any adaptive strategy. On its chosen set S both v and −v yield that transcript for every v in the intersection. This gives the lower bound. Repeated calls cannot help against these replies. For finitely many linear targets with maximum absolute error and separate estimates, put the maximum over targets inside the infimum. The vector version permits outputs that need not come from one common x.

The key is that every design encounters its full worst-case ambiguity at the same prescribed replies. This is a sufficient condition. Failure of the condition alone proves no adaptive advantage.

### Linear specialization and three transfers

For linear scalar rows a with positive error bounds, take the fixed replies zero. The sets are slabs. For finite S, linear programming duality gives

$$\sup_{|av|\le\epsilon_a}|t(v)|=\min_{\sum_{a\in S} c_a a=t}\sum_{a\in S}\epsilon_a |c_a|.$$

Infeasible reconstruction means infinite error. A matching direction and formula certify optimality. The three examples use different facts to evaluate the same intersection.

**Graph distances.** Query potential differences on edges of an unweighted connected graph G with unit errors. Estimate all G-edge differences separately. For queried subgraph H the error for edge ij is its H-distance. Path sums give the upper bound. Distances from i give the dual direction, and disconnected components may be translated independently. Minimizing the largest edge distance over H with at most k edges gives the graph spanner objective. For a cycle with one edge omitted this is n−1 versus 1 on the full cycle.

**Finite transport.** On n distinct metric sites with distances D allow all differences with bounds $\epsilon_{ij}=D(i,j)$. Seek $\sum b_i x_i$ with nonzero masses summing to zero. A coefficient representation is a signed flow with divergence b. Its weighted norm is transport cost. Orient the flow, remove circulations and shortcut source-to-sink paths by the triangle inequality. Conversely direct transport gives a flow. This proves finite Kantorovich–Rubinstein duality from the displayed formula. At budget k a flow has at least n−k balanced components. In each balanced block an optimal transport plan may be made acyclic by alternating adjustments around bipartite cycles, choosing a non-increasing direction until an edge disappears. Thus the error equals the least sum of separate block costs over balanced partitions with at least n−k blocks.

**Polynomial differentiation.** Query a real polynomial of degree at most n on [−1,1] with unit errors, targeting its derivative at 1, n at least one. The direction $T_n(\cos\theta)=\cos(n\theta)$ has magnitude at most one everywhere and endpoint derivative $n^2$ by the sine quotient limit. At $x_j=\cos(j\pi/n)$ the derivative weights $L_j'(1)$ of the Lagrange basis have signs $(-1)^j$. For j positive differentiate the vanishing factor $x-1$ and count j negative denominator factors. For j zero the derivative is a sum of positive reciprocals. Hence their absolute sum is $T_n'(1)=n^2$. Fewer distinct points cannot suffice since the product of $x-y$ over sampled y has positive derivative at 1 and vanishes on all samples (use x for no samples). This recovers the optimal endpoint result. The full interval Markov inequality in v23 uses an additional oscillation argument.

## 2. POWER-025 · Nonlinear sensors and the limits of the reduction

For a linear map A into a real Euclidean space and real $p\ge1$ let

$$f(x)=\|Ax\|^{p-1}Ax,$$

with zero mapped to zero. For p=3 each output coordinate can depend on every component of Ax. Under Euclidean error ε this sensor is exactly equivalent **for the preceding minimax problem** to observing Ax with error $\epsilon^{1/p}$. This concerns optimal worst-case errors. Individual noisy replies can have different feasible sets.

**Proof.** Write $G(u)=\|u\|^{p-1}u$. Then

$$\|G(u)-G(v)\|\ge 2^{1-p}\|u-v\|^p.$$

For nonzero vectors fix lengths r,s and let z be the cosine of the angle. After squaring, the left side is affine in z and the proposed right side is convex in z. It suffices to check the endpoints. At z=1 use $|r^p-s^p|\ge|r-s|^p$ by superadditivity on nonnegative arguments. At z=−1 use $r^p+s^p\ge2^{1-p}(r+s)^p$ by convexity. A zero vector is immediate. Therefore a pair sharing a reply has $\|A(x-x')/2\|\le\epsilon^{1/p}$. This is precisely the symmetric zero-reply condition in §1. The proof permits different exponents and bounds on every sensor.

For scalar rows the budget formula now minimizes $\sum_i\epsilon_i^{1/p_i}|c_i|$ over representations using at most k rows. Equal powers and common errors preserve the optimal designs. Mixed powers can change them.

**Worked switch.** For unknown real x,y and target x+y offer x, y and $(x+y)^3$, all at error ε. One call has error $\epsilon^{1/3}$. With two or more the exact error is $\min(2\epsilon,\epsilon^{1/3})$, since the symmetric feasible region imposes both bounds and the direction x=y attains the smaller. The switch is at $\epsilon=2^{-3/2}$. Extra measurements help below it. An exactly sufficient sensor can be the less stable choice at small noise.

**Outside the condition.** Here is a continuous nonlinear menu at error one where adapting matters. Define $g_L(x)$ as 1 on $x\le-1$, zero on $x\ge0$, linear between, and $g_R(x)=g_L(-x)$. Let $g_M(x)$ be 1 on $|x|\le3$, zero on $|x|\ge4$, linear on each transition. Offer x and the three values $g_i(x)y$, targeting y on the whole plane.

Read x first, obtaining z. For $z\le-2$ take L, for $z\ge2$ take R, otherwise take M. The selected multiplier is always one, so error is at most one. Inputs $(0,\pm1)$ permit the all-zero transcript, giving equality. Every fixed pair omits a gate. At x equal to −5, 0 or 5 only L, M or R respectively is active. Choose the omitted gate's site and vary y arbitrarily. Fixed-pair error is infinite. Thus the common-center theorem cannot extend unchanged to arbitrary nonlinear menus.

## 3. BLOCK-025 · Constant relative loss for polynomially growing depth allowance

As in earlier notes, a known nonnegative vector splits into unrestricted nonnegative real weights X and Y indexed by 1 through B. Set $T(j)=\sum_i X_i\min(i,j)$. Seek T(B) from unit-error comparisons $K(a,b)=T(a)+T(b)-T(a+b)$ with positive integer inputs and $a+b\le B+d$, where $1\le d\le B$. Clip indices at B. Let m be the minimum noiseless query budget. Write R for the optimal factor at m divided by the unrestricted factor.

The linear formula of §1 applies to worst cases over all combined vectors. The T coordinates invert by taking first differences and then adjacent slope differences, with initial T(0)=0 and terminal slope zero. Choose one near-optimal direction per subset of the finite menu, or arbitrarily large finite null witnesses on nonspanning sets. A single sufficiently large baseline in X and Y absorbs all these perturbations with opposite compensation in Y. Answer there and perturb in either direction for the adaptive transcript actually chosen. This centering argument uses linear comparisons. No nonlinear transfer for the nonnegative split is assumed.

Put $q=\lceil B/d\rceil$. For q=1 the target can be read directly and R=1. Otherwise define

$$h=\lceil\log_2 q\rceil,\quad N=2^h,\quad b=\min(h,\lfloor\log_2(d+1)\rfloor),\quad \ell=\lceil h/b\rceil-1.$$

**Proposed bounds.**

$$m\le h+1+2\ell,\qquad R\le 2\cdot4^\ell.$$

Moreover a design within this budget has factor less than four times unrestricted. For every fixed $\alpha>0$, the ratio **at the actual shortest budget** is uniformly bounded when $d\ge q^\alpha$. Indeed $h\le2\log_2 q$ and $\lfloor\log_2(d+1)\rfloor\ge(\alpha/2)\log_2 q$ in this regime. This gives $\ell\le\lceil4/\alpha\rceil$ and the asserted constant. The constants are loose.

### Construction

Round B up to the nearest multiple W of $2^b$, allowing equality. Then $B\le W\le B+d$ and $W\le Nd$ since Nd is a multiple of that power. Split W into a leading seed $s=\lfloor W/N\rfloor\le d$ and the h lower bits. The lowest b bits are zero. Split the remaining h−b bits into blocks of width b starting from the low end, permitting a shorter top block. There are ℓ such blocks. Every digit is at most $2^b-1\le d$.

Start with $T(s)=K(s,B)$ if s is positive, or the known zero otherwise. Scan bit positions h−1 down to zero. Double the running index by a comparison, skipping zero. At each positive multiple i of b below h add the digit whose low bit has position i. A positive digit a costs at most one seed read $K(a,B)$ and one comparison to add it. Adding to zero simply installs the seed. This recurrence builds $sN+\sum_i a_i2^i=W$. The last b positions are doublings, so every earlier index is at most $W/2\le B$ and the last sum respects the cap. The target is T(W)=T(B).

Each seed contributes one leaf in the expanded addition tree. Doubling duplicates the current tree. Thus the number of leaves is at most $N+\sum_{i=1}^{h-1}2^i<2N$. A tree with L leaves has propagated error at most $2L-1$ even with reused readings. To see the claimed factor below four, we give a lower bound for unrestricted error exceeding N.

### A lower certificate

Write $B=(q-1)d+r$ with $1\le r\le d$. Set $g(j)=\lfloor j/d\rfloor+\min(1,(j\bmod d)/r)$ and $v_j=2g(j)-1$ on the first B coordinates. For sums up to B the defect $g(a)+g(b)-g(a+b)$ lies in [0,1]. Without a carry use monotonicity and subadditivity of $f(u)=\min(1,u/r)$. With a carry the residue terms satisfy $f(u)+f(w)\ge1+f(u+w-d)$ by concavity on the fixed-sum segment in $[0,d]^2$, and their sum is at most 2. For sums from B to B+d, monotonicity bounds $g(a)+g(b)$ between q and q+1. At B use the previous defect bound, and at B+d the residues sum to r or r+d when r<d, giving at most q+1 by substitution. For r=d the function is linear. Therefore every query on v has magnitude at most one and $v_B=2q-1>N$. The matching upper factor follows by reading T(d) and adding d repeatedly until qd. This proves the unrestricted value and the construction's ratio below four.

### Why the bound transfers to the minimum budget

A good longer design alone cannot bound the error at m. We use the ordered-minor argument from v23, restated here. Any minimum spanning set consists of m independent integer rows. Retain the target column and m−1 ordinary columns forming an invertible matrix. By Cramer's rule its reconstruction norm is bounded by the sum of absolute maximal minors of the ordinary part, since the determinant is a nonzero integer.

Each ordinary row is the average of $2u_a-u_{\min(a+b,B)}$ and $2u_b-u_{\min(a+b,B)}$, with missing or target units zero. Draw one independently per row. By multilinearity the signed cofactor vector is the mean of the realized vectors. In a realization choose a pivot row for each distinct nonzero first unit. Say there are r pivots and k=m−r extra rows. The pivot block is triangular with diagonal 2 since a nonzero trailing unit has larger index than a nonzero first unit.

Deleting an extra row gives a determinant at most $2^r$ in magnitude. Eliminate the pivots by substituting $u_i=u_j/2$ for a pivot $2u_i-u_j$. This terminates by order. Each extra row becomes the difference of two scaled remaining units with scales in [0,1], after subtracting the pivot with matching first unit if present. Each such row is a convex combination of differences of units or zero, by independently retaining the terms with probabilities their scales. Determinants of these unscaled matrices are 0 or ±1 by expansion along a row of support at most one, or zero row sums when none exists. The residual determinant is thus at most one in magnitude.

Let P and E be the absolute cofactor sums on pivot and extra rows. Then $E\le k2^r$. The signed cofactor combination of ordinary rows vanishes. The leading pivot terms have norm 2P, bounded by the remaining terms of total norm at most $P+E+2E$. Hence $P+E\le4k2^r\le2^{m+1}$ since $k\le2^{k-1}$. Averaging gives the same bound on the original norm. If $m<h+1+2\ell$, integrality gives

$$R\le 2^{m+1}/(2q-1)<2\cdot4^\ell.$$

If m equals the constructed budget, the construction itself gives ratio below four, sufficient when ℓ is positive. For ℓ=0 the construction has only the leading seed and at most N leaves, giving ratio below two. A sequence with R tending to infinity would need $\log(d+1)/\log q\to0$. This leaves fixed d and other subpolynomial allowances open. No universal bound or divergence is proved.

## 4. Review and reproduction

Run `python3 diagnostics/radius.py`. Exact checks cover all depth pairs through B=400 and selected boundary designs through h=100, signed power inequalities and cubic ambiguity pairs. The depth checks independently combine comparison rows and verify target reconstruction, coefficient cost and budget. They do not establish minimality, the cofactor estimate or the general nonlinear theorem. Review the shared reply condition, the partly filled highest block, and the distinction between the constructed budget and the true minimum.
