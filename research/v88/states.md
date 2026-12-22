# V88 · Exactly how much information can a linear update carry through one join?

STATES-088. Hand proof with [finite checks](../../diagnostics/states88.py). This concerns the *single join with a fixed space of endpoint states* defined below. It imposes a condition on every local input. A restriction involving several joins at once, cancellations that appear only at the end of a chain, or an approximation to the displayed identity need not meet that condition.

For the six pairs, $n$ copies have $6^n$ possible complete labels. The largest dimension passed through this model of a join is **exactly $3^n$**, even allowing arbitrary field coefficients. There is also an exponential loss for a large class of smaller target sets. These are bounds on the model, with no conclusion that the [tensor price gap](relay.md) is positive.

The checks exercise the attaining construction on 183 group relations, including every nonempty choice of $D$ in $S_3$, with 55,905 assignments. The first three powers of the six pairs give endpoint dimensions $3,9,27$. For the single six-pair relation, 1,134 deletion and permutation choices test the counting step of the upper bound. The 558 choices passing the necessary support and dimension tests are not asserted to yield solutions.

Three extensions are [the common quotient for lost columns](puncture.md), [sharp thresholds for ternary words](boundary.md), and [a rank argument with arbitrary target deletions](deficit.md).

## 1 · The identity being tested

Use the group relation of [V87, seam §1](../v87/seam.md),
$$
 E=\{(x,y)\in G^2:x^{-1}y\in D\},\qquad \varnothing\ne D\subseteq G,
$$
where $G$ is finite. For $n\ge1$ abbreviate $\mathcal E=E^n$, $N=|G|^n$, $M=|D|^n$. Thus there are $N$ rows and $N$ columns in the word relation, each with $M$ neighbors. Write
$$
 t=\big|\{h\in G:hD^{-1}=D^{-1}\}\big|.
$$
Two columns will be called twins if they have the same neighbors. Each column has a class of $t$ twins, counting itself, since its neighbors are $yD^{-1}$. On words each class has size $t^n$.

Fix a field $K$ and target set $\mathcal F\subseteq\mathcal E$ meeting every column. Choose vectors $w_a\in K^L$ for $a\in\mathcal E$ spanning $K^L$, and an invertible linear map $C_d:K^L\to K^L$ for each $d\in\mathcal F$. Zero vectors among the $w_a$ are allowed. A join has local inputs $a=(x,y)$ and $b=(u,v)$. As in V87 the first observer knows $x,b$, the second knows $a,v$, and the center knows $a,b$. Permit arbitrary output vectors $p_{x,b},q_{a,v}\in K^N$ at the two observers, and arbitrary coefficients $c_d[a,b]$ at the center. Require for all $a\in\mathcal E$ and $d=(r,s)\in\mathcal F$
$$
 \sum_{b=(u,v)\in\mathcal E} c_d[a,b]\,
 p_{x,b}\otimes q_{a,v}\otimes w_b
 =e_r\otimes e_s\otimes C_dw_a .
\tag{1}
$$

The sum over $b$ permits cancellation. The point of requiring (1) at each step is that, when identities are used successively, the endpoint state after fixing successive outputs is acted on by a product of invertible maps. For example, two joins with outputs $d_1,d_2$ leave $C_{d_2}C_{d_1}w_a$ after summing from the right. For $L=|\mathcal E|$, coordinate states and permutation updates this includes the exact reversible tables behind [V87, Latin §2](../v87/latin.md). An arbitrary local restriction of the whole chain has no obligation to preserve this particular state space at every step.

## 2 · Two bounds

For the full target $\mathcal F=\mathcal E$ the maximum is
$$
\boxed{L_{\max}=N t^n.}\tag{2}
$$
In particular the full endpoint dimension $NM$ is possible exactly when $D$ is a coset of a subgroup. Indeed the stabilizer defining $t$ acts freely on $D^{-1}$ by left multiplication, and $t=|D|$ exactly when this is a single orbit.

For general $\mathcal F$ meeting every column, write $d_s$ for its degree at column $s$ and $\delta=|\mathcal F|/(NM)$. Put
$$
 \rho_n=M^{-2}\max_{|S|=|T|=M}|\mathcal E\cap(S\times T)|.
$$
Then
$$
 \boxed{L\le NM\,\rho_n\frac{N M^2}{\sum_s d_s^2}
                   \le NM\,\rho_n/\delta^2 .}\tag{3}
$$
For the six pairs the [V87 estimate](../v87/seam.md) gives $\rho_n\le 0.86172477^n$. Consequently even retaining an $\exp(-o(n))$ fraction of target edges leaves an exponential obstruction under (1), provided every column still occurs. The statement concerns deleting target edges. It does not allow errors in (1).

## 3 · Why linear combinations are limited

Call $a$ active if $w_a\ne0$. At an active $a$, form the $N$ by $N$ matrix $Q_a$ whose columns are $q_{a,v}$. The right side of (1) contains every $e_s$ on the second observer, with nonzero complementary tensor. Thus $Q_a$ is invertible. For each active $a$ choose a permutation $\pi_a$ with
$$
 (Q_a^{-1})_{v,\pi_a(v)}\ne0\quad\text{for every }v .
$$
A nonzero term in the determinant gives one. Applying row $v$ of $Q_a^{-1}$ on the second observer of (1) gives
$$
 \sum_{u:(u,v)\in\mathcal E} c_{(r,s)}[a,(u,v)]\,
      p_{x,(u,v)}\otimes w_{(u,v)}
  =(Q_a^{-1})_{v,s}\ e_r\otimes C_{(r,s)}w_a.
\tag{4}
$$

Fix $x$ and take $b_x$ active labels $a=(x,y)$ whose $w_a$ are a basis of the span for this $x$. Then $b_x\le M$. At fixed $v$ let $k_{v,s}$ count these basis labels with $\pi_a(v)=s$. Write $T=\{s:k_{v,s}>0\}$. By (4), for each $s\in T$ all its $\mathcal F$-neighbors belong to
$$
 S=\{r:e_r\in\operatorname{span}\{p_{x,(u,v)}:(u,v)\in\mathcal E\}\}.
$$
Both $|S|$ and $|T|$ are at most $M$. Also
$$
 k_{v,s} d_s\le M.
\tag{5}
$$
Indeed, for each neighbor $r$ the right sides in (4) from those $k_{v,s}$ labels are independent because $C_{(r,s)}$ is invertible. Different $r$ give a direct sum. All these tensors belong to the same space spanned by the $M$ terms $p_{x,(u,v)}\otimes w_{(u,v)}$.

For the full target every $d_s=M$, so $k_{v,s}\le1$. If $T$ is nonempty, every column in $T$ has exactly $S$ as its full neighbor set. Hence they are twins and $b_x=|T|\le t^n$. Summing over $x$ bounds $L$ as in (2).

For the general bound, enlarge the two sets to size $M$ if necessary when applying the rectangle estimate. Thus
$$
 \sum_s k_{v,s}d_s^2\le M\sum_{s\in T}d_s
       \le M|\mathcal E\cap(S\times T)|\le M^3\rho_n .
$$
Sum over $v$. Since each $\pi_a$ is a permutation, $\sum_v k_{v,s}=b_x$ for every $s$. This gives $b_x\sum_s d_s^2\le N M^3\rho_n$. Use $L\le\sum_x b_x$ and $\sum_s d_s^2\ge N(\delta M)^2$ to obtain (3).

## 4 · Attaining the full-target bound

Number the elements within every class of twin columns by $\eta(v)\in\mathbb Z/(t^n)$, using a bijection on each class. Work in dimension $N t^n$, with states
$$
 w_{(x,y)}=e_{x,\eta(y)} .
$$
These span because every row meets an entire twin class. Products in the next formulas are in $G^n$ and preserve the order of factors.

At the first observer output $e_{xu}$. At the second output $e_s$, where $s$ is the twin of $xv$ with number $\eta(y)+\eta(v)$. Left translation takes twins to twins and preserves the relation. Thus $d=(xu,s)$ is an edge. At fixed $a$, the map $b\mapsto d$ is a bijection. Given $d=(r,s)$, take $u=x^{-1}r$ and the unique $v$ in the twin class of $x^{-1}s$ numbered $\eta(s)-\eta(y)$.

Take $c_d[a,b]$ to be the indicator of this assignment and put
$$
 C_{(r,s)} e_{x,k}=e_{x^{-1}r,\,\eta(s)-k}.
$$
This is a permutation. The sole surviving term on the left of (1) gives exactly its right side. The construction uses only zeros and ones.
