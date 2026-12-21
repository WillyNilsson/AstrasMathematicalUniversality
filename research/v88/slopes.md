# V88 · Identical individual tests can give exponentially different joint tests

**Scope.** This is an exact finite problem suggested by the [amplification proof](certificate.md). It isolates an obstruction to combining the tests at the original radius. It gives no counterexample to the asymptotic comparison in [blocks](blocks.md), where the testing exponent is chosen after the list-height exponent is bounded.

## 1 · What is being measured?

There are $t$ slots in $\mathbb Z^2$. The target at every slot is $Y=(0,1)$, with $X=(1,0)$ its partner. A single vector $c_i$ is available cheaply at slot $i$. For $0\le p\le t$ find an integer multilinear form $F$ with

* $F(Y,\ldots,Y)\ne0$,
* $F(v_1,\ldots,v_t)=0$ whenever **fewer than** $p$ of the $v_i$ differ from $c_i$.

Its height is the largest absolute coefficient, equivalently the maximum of $|F|$ on all tuples from $\{X,Y\}$. Write $H_p$ for the least possible height. For $p=0$ it is one. For $p=1$ the form must vanish on the one all-cheap tuple. When $p=t$ it must vanish even if only one input is cheap. These nested tests quantify how much allowing more exceptions improves detection of the target.

Fix $M\ge1$ integral, $a+b=t$, and let $a$ of the generators be $u=(M,1)$. Two choices of the other $b$ generators give two exact answers.

| Other generators | Least height $H_p$ | Range |
|---|---|---|
| $v=(M+1,1)$ | $M^{(p-b)_+}(M+1)^{(p-a)_+}$ | All |
| $w=(1,M)$ | $M^{(p-b)_++(p-a)_+}$ | $b\le a$ or $b\le p$ |

Here $r_+=\max(r,0)$. [`V88.Slope.least`](lean/V88/Minimum.lean) and [`V88.Slope.swap_least`](lean/V88/Swap.lean) prove the two minimum statements for every ordering, including the boundary cases.

**Why the second line matters.** A primitive integer normal to $u$ or $w$ has maximum coefficient $M$ and Euclidean norm $\sqrt{M^2+1}$. Each detects $Y$. Even the size of the cheap generator is the same. Take $t=2k$ and $p=k$. With all generators $u$ the least height is $M^k$. Switching exactly half of them to $w$ changes the least height to one. For $M=10$ and $t=20$, those heights are $10^{10}$ and $1$. Thus the individual thresholds and sizes, even known exactly, do not determine the height required to distinguish the product. The example changes the relative orientation of the target and the generator. A simultaneous relabeling of both coordinates on each factor would preserve everything.

## 2 · Upper bounds by pairing

Set $i=(p-b)_+$, $j=(p-a)_+$, $k=p-i-j$. Use $i$ singletons of the first kind, $j$ of the other kind and $k$ disjoint mixed pairs. This is feasible because $i+k=p-j\le a$ and $j+k=p-i\le b$, with $i+j\le p$. Unused positions are read by their second coordinate.

On a singleton take a primitive integral normal to the corresponding generator. Each normal is nonzero at $Y$. On a pair with arguments $(x,y)$ and $(z,w')$, take one of
$$
xw'-yz+yw'\quad\text{for }(u,v),\qquad
yw'-xz\quad\text{for }(u,w).
$$
They vanish at the required pairs, return one at $(Y,Y)$ and have height one. Multiply the factors. To get a nonzero result requires changing at least one entry in each of $p$ disjoint groups. Since their variables are disjoint, heights multiply. This proves both upper bounds with no condition on $b$.

## 3 · Lower bound for consecutive slopes

More generally take $a$ slopes $M$ and $b$ slopes $N$, with generators $(d_i,1)$. Expand $Y=c_i-d_iX$ in all slots. Every surviving term has at least $p$ slots in which the second summand was used. At least $(p-b)_+$ of them have slope $M$ and at least $(p-a)_+$ have slope $N$. Therefore the nonzero integer $F(Y,\ldots,Y)$ is divisible by $M^{(p-b)_+} N^{(p-a)_+}$. Its absolute value is a lower bound for the height. Taking $N=M+1$ proves equality. [The divisibility lemma](lean/V88/Slope.lean) actually allows any common divisor of all surviving products of slopes.

## 4 · Lower bound for the coordinate swap

At each slot choose $(U_i,V_i)=(X,Y)$ for $u$ and $(Y,X)$ for $w$. Thus $c_i=MU_i+V_i$. Write $f_S$ for the coefficient with $U_i$ on $S$ and $V_i$ elsewhere. The target coefficient is indexed by the set of all $b$ reversed slots. Pick a set $S$ of **minimum cardinality** with $f_S\ne0$. Let $s=|S|\le b$.

* On the complement of $S$, write $V_i=c_i-MU_i$. Every surviving summand has to use at least $(p-s)_+$ of the terms $-MU_i$. Hence $M^{(p-s)_+}\mid f_S$.
* Put $c_i$ on $S$ and $V_i$ elsewhere. The expansion gives exactly $M^s f_S$, since every proper subset of $S$ has zero coefficient. This is nonzero, so $t-s\ge p$.

Consequently $H_p\ge M^{(p-\min(b,t-p))_+}$. If $b\le a$ or $p\ge b$, this exponent is exactly $(p-b)_++(p-a)_+$. The proof of [`degree`](lean/V88/Degree.lean) is the complementary test in the second bullet.

## 5 · A false extension, and the large-slope limit

For $a=0,b=2,p=1,M=2$ both generators are $(1,2)$. The form
$$
yw'-xw'-yz
$$
has height one, vanishes on the cheap pair and returns one at the target. The unrestricted formula would have given two. In fact if $a=0$, $p=1$ and $b\ge M$, use
$$
\prod_i y_i-\sum_{i=1}^{M} x_i\prod_{j\ne i} y_j.
$$
It is one at the target and $M^b-M M^{b-1}=0$ at the cheap tuple.

There is still a fixed-dimension asymptotic statement **by hand**. In the remaining regime $b>a$, $p<b$, set $q=(p-a)_+$. Fill the first $a$ slots with $Y$ and the remaining $b$ slots with $(1,z)$. The resulting integer polynomial $G(z)$ has degree $b$ because its leading coefficient is the nonzero target value. Expanding about $z=M$ shows $(z-M)^q\mid G$ in $\mathbb Z[z]$. Indeed fewer than $q$ changed positions among the last $b$ give zero, with the first $a$ already allowed to differ. The lowest nonzero coefficient of $G$ is divisible by $M^q$, by multiplication with $(z-M)^q$. Each coefficient is a sum of at most $\binom{b}{\lfloor b/2\rfloor}$ entries of the original form. Thus
$$
\frac{M^q}{\binom{b}{\lfloor b/2\rfloor}}\le H_p\le M^q .
$$
For fixed $t,a,b,p$ this recovers the exact exponent as $M$ tends to infinity. The binomial factor can grow exponentially with the number of blocks, so it leaves an open problem when $t$ grows.

## 6 · Independent checks

[slopes88.py](../../diagnostics/slopes88.py) searches small integer boxes without using the factorization to decide feasibility. It splits the coefficients into two halves, enumerates their possible vectors of values on the required tests and checks for opposite vectors, requiring the target coefficient to be positive. Negating the whole form makes this sign choice harmless. It also checks the factored constructions and the failure in §5 separately.
