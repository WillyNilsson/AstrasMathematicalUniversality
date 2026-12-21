# V88 · Testing a prescribed price by ordinary distance

**Status.** Hand theorem for review. This is a fixed-placement, one-number-field version of the transition through the infinite place in [Rodgers R2 §2][r2]. It gives a quantitative bound using the **size of the approximant**. The resulting [ideal test](idealtest.md) permits even a sequence of different large prime ideals with no powers taken. This argument uses no geometric extraction or choice among different witnesses.

## 1 · A criterion in ordinary norms

Fix one number field $K$ with $O=O_K$, $d=[K:\mathbb Q]$, absolute values extending the usual ones on $\mathbb Q$ and $n_v=[K_v:\mathbb Q_v]/d$. At a fixed nonempty set of sites let $R$ be positive except at zero where it vanishes, invariant under nonzero $K$-scalars, multiplicative on tensor products on these sites, and subadditive under ordinary sums. Allow all finite alphabets. Take $N_v$ the maximum entry norm at finite places and either the absolute sum or the Frobenius norm at **all** infinite places. Write
$$
 A(X)=\max_{w\mid\infty} N_w(X).
$$
Use $H=\log R$ with value $-\infty$ at zero in the [residual definition](reverse.md). At a given placement division of a log geometry by its positive width does not change $c_v$. Define the product condition
$$
 \mathcal P\qquad \sum_v n_v c_v(T)\ge0\qquad(0\ne T\text{ over }K).
\tag{1}
$$
This means every finite sum containing the infinite and denominator places is nonnegative. It allows unrelated cheap subtractions at each place.

For real $s\ge1$ test all pairs of the same format satisfying
$$
 0\ne Y\text{ integral},\quad D\text{ over }K,\quad
 A(Y-D)\le e^{-1},\qquad A(D)\le e^s.
\tag{2}
$$
Here integrality of $Y$ means all entries are in $O$. In (2), $D\ne0$ by the scalar product formula on a nonzero entry of $Y$. Write $L=\log R(Y)-\log R(D)$. Then exactly one of the following holds.

* Under $\mathcal P$, **every** test has $L\le\log(32(1+s))$.
* If $\mathcal P$ fails, some $\epsilon>0$ gives $L\ge\epsilon s$ for **every sufficiently large** $s$ on some test even with at most $e^s$ entries and $aD$ integral for a positive rational integer $a\le e^s$.

Consequently even with both extra caps the test is equivalent to $\mathcal P$ if one only requires sublinear maximum loss along one unbounded sequence. These capped sets are finite up to format conventions, since elements of $O$ bounded in every embedding form a finite set. The test asks about a specified price and supplies no algorithm for its evaluation.

## 2 · A bound that also works for an ideal

More generally let $\mathfrak a$ be a nonzero integral ideal, including $O$, and let $g=d^{-1}\log |O/\mathfrak a|$. Assume $\mathcal P$. Suppose
$$
 0\ne Y\in\mathfrak a\ \text{entrywise},\qquad
 A(Y-D)\le e^{g-1},\qquad A(D)\le e^{g+s}.
\tag{3}
$$
Then $R(D)/R(Y)\ge 1/(32(1+s))$. In fact, a nonzero entry of $Y$ has absolute field norm at least $e^{dg}$, so $D\ne0$. At finite places, taking zero as subtraction gives
$$
 \sum_{v\text{ finite}}n_v c_v(Y)\le
 -\sum_{\mathfrak p}\frac{\log |O/\mathfrak p|}{d}
      \operatorname{ord}_{\mathfrak p}\mathfrak a=-g .
$$
Thus the weighted sum of the **infinite** residuals is at least $g$.

Write $u=R(D)/R(Y)$ and $t=1/(4(1+s))$. In the ordered expansion of
$Y^k=(D+(Y-D))^k$ keep the sum $W$ of the words with more than $tk$ copies of $D$. At every infinite place the remaining norm is at most
$$
 2^k \exp(k(g-1+t(1+s)))=\exp(k(g-3/4+\log 2)).
$$
The exponent per copy is strictly below $g$. By collecting the ordered subsets as in [retention (5)](retention.md),
$$
 R(W)\le R(Y)^k \left(\frac{1+2u}{2^t}\right)^k .
$$
If the parenthesized ratio were below one, the same $W$ would make every infinite residual strictly smaller than $g$. Hence $2u\ge 2^t-1\ge t\log 2$, which is stronger than the claimed bound. No denominator of $D$ enters. Setting $\mathfrak a=O$ proves the first assertion for (2).

**Useful variant.** Replace $-1$ by $-h$ in (3), $h>\log 2$. The same proof gives
$$
 2u\ge 2^{(h-\log 2)/(h+s)}-1
\tag{4}
$$
by approaching the exponent from below. In particular a precision proportional to $s$ gives a positive fraction independent of the format. The shift $\log 2$ is the cost of the crude word count. For any fixed $h>0$ one may instead bound $\sum_{j\le tk}\binom kj\le ((1+x)x^{-t})^k$ with $0<x<1$ and $\log(1+x)<h$. Then take $t$ just below $(h-\log(1+x))/(h+s-\log x)$.

## 3 · A failed product produces cheap real approximations

Suppose (1) fails. Choose one $T$, a finite set $\Sigma$ containing the infinite and denominator places, finite real numbers $a_v>c_v(T)$ and $\tau>0$ with
$$
 \sum_{v\in\Sigma}n_v a_v<-3\tau .
$$
Use the [common length argument](reverse.md#3--synchronizing-the-local-approximations) of [Rodgers Lemma 2.1][r2] separately at each place. For all sufficiently large $m$ choose arrays $Z_v$ of the format of $T^m$ such that
$$
 R(Z_v)\le e^{-\eta m}R(T)^m,\qquad
 N_v(T^m-Z_v)\le e^{ma_v}.
\tag{5}
$$
One $\eta>0$ works throughout. Their sizes in all embeddings grow at most exponentially, and an integer of the form $b^m$ for fixed $b\ge1$ clears them all, by the fixed-block construction. Add the finite places over $b$ if needed, with $a_v=0$ and $Z_v=0$ at the newly added places.

Choose $0\ne q_m\in K$ with
$$
 \begin{aligned}
 |q_m|_v &\le e^{-ma_v} &&(v\text{ finite in }\Sigma),\\
 |q_m|_v &\le 1 &&(v\notin\Sigma),\\
 |q_m|_w &\le e^{-m(a_w+\tau)} &&(w\mid\infty).
 \end{aligned}
\tag{6}
$$
Here is the lattice argument. The finite constraints specify a fractional ideal with exponents $\lceil ma_v e_v/\log p\rceil$ at $v\mid p$ of ramification $e_v$. Its absolute norm is at most $C_K'\exp(dm\sum_{v\in\Sigma,\ v\nmid\infty}n_v a_v)$ with a constant depending also on the finite list, by rounding each exponent once. The lattice covolume is a field constant times this norm, by index and common denominator clearing. The real intervals and complex disks of the last line have product volume a field constant times $\exp(-dm(\tau+\sum_{w\mid\infty}n_w a_w))$. The volume divided by the covolume grows exponentially. The convex body theorem gives (6) for large $m$ (equivalently, two points of the half-sized body agree modulo the lattice). A fixed integer to the power $m$ clears $q_m$ by the first two lines. No ideal needs to be principal.

For each finite $v$ in $\Sigma$ choose $l_v\in O$ congruent to 1 at $v$ and 0 at the other finite places in $\Sigma$, all to order $Cm$ for a sufficiently large fixed integer $C$. Use the Chinese remainder theorem. Representatives of exponential size exist by reducing the integral basis coordinates modulo $(\prod_{p}p)^{Cm}$ over the underlying rational primes. Put
$$
 Z_f=\sum_{v\in\Sigma,\ v\nmid\infty} l_v Z_v,\qquad
 Y=q_m(T^m-Z_f).
$$
Then $Y$ is integral. At each finite $v$ the term $q_m(T^m-Z_v)$ is integral by (5)–(6). The errors $q_m(Z_v-Z_f)$ are integral there by the choice of $C$, since all denominator orders are $O(m)$. There are no other denominator places.

At the infinite places form $Z_\infty=\sum_{w\mid\infty}d_w Z_w$ using the [integral basis rounding of the archimedean idempotents](reverse.md#4--one-subtraction-for-all-infinite-places). With sufficiently fine dyadic denominator $2^{Cm}$, enlarged independently if needed, $N_w(T^m-Z_\infty)\le 2e^{ma_w}$ for every $w$. Set
$$
 D=q_m(Z_\infty-Z_f).
$$
Now $A(Y-D)\le 2e^{-\tau m}$. Both $Z_f$ and $Z_\infty$ have $R$ at most $|\Sigma|e^{-\eta m}R(T)^m$, by scalar invariance and subadditivity. In particular $Y\ne0$, $R(Y)\ge R(T)^m/2$ and $R(D)/R(Y)\le 4|\Sigma|e^{-\eta m}$ for large $m$. The entry count, $A(D)$ and a positive rational denominator of $D$ are all at most $e^{C_1m}$ for a fixed $C_1\ge1$. Taking $m=\lfloor s/C_1\rfloor$ proves the second assertion of §1. The proof gives exponentially small error and one denominator base, facts used below in the [ideal test](idealtest.md).

## 4 · Necessity of integrality and of simultaneous control

Over $\mathbb Q$ let $R$ be ordinary matrix rank. If integrality of $Y$ is dropped, take $D$ supported at $(1,1)$ with entry 1 and $Y=D+I_r/(10r)$ on disjoint rows and columns. Both norms of the error are at most $1/10$ but $R(Y)/R(D)=r+1$. For an integral example with **only one** infinite embedding controlled in a field with several, use $\mathbb Q(\sqrt2)$ and replace $1/(10r)$ by $(\sqrt2-1)^k$ with $k$ large. Its other conjugate grows. These invalidate the uncapped uniform bound in §1 under the respective changes. Matrix rank obeys (1) by the minor argument, or by the ordinary determinant bound at the infinite places and the product formula. In the minor argument take the tensor power of a nonzero maximal square minor, subtract a matrix of exponentially smaller rank, and expand by columns. At most that smaller rank many columns can come from the subtraction. Its local norm is bounded by the maximum of the original and residual norms up to a factor two. Use ultrametricity at finite places and Hadamard on each determinant at infinite places. There are at most two to the minor dimension many column choices. After dividing the log determinant by the minor dimension and the tensor length, column-count and triangle factors tend to zero. Use the fixed tensor-power minor at every place.

[r2]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-2.md
