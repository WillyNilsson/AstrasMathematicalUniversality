# V88 · Full support and an exponentially small fraction of varying dimensions

[Question](linearspan.md) · [Common eigenvalues](threespectra.md) · [Keeping all signs](pencilsigns.md)

## 1 · Fix the length, vary a single power of two

Write $P(b,c)=\sum_{j=0}^m p_j b^j c^{m-j}$ and identify a linear functional with its list of coefficients on these monomials. Each functional supplies an array in [the linear span](wordline.md). Set
$$
 L_0(P)=(m+1)!\int_0^1 P(-u,1-u)\,du
       =\sum_j p_j(-1)^j j!(m-j)! .
$$
Thus the array has integer entries. Every allowed coefficient after restoring the known permutation sign is nonzero. Indeed on a word with counts $i,j,k$, $a=1$, $-b=u$ and $-c=-(1-u)$ on this interval, giving sign $(-1)^k$ in the word table.

The following pattern in the [common eigenvalues](threespectra.md) is crucial.
* $L_0(Q_{1,0})=(m+1)!$, and $L_0(Q_{1,s})=0$ for $s>0$. In the first cut the integral gives $\sum_{l=0}^s\binom{s}{l}^2(-1)^{s-l}(s-l)!l!/(s+1)!$, apart from the common factor. It vanishes by the binomial theorem.
* All $L_0(Q_{2,s})$ and $L_0(Q_{3,s})$ are nonzero. For the second cut the sign throughout $0<u<1$ is $(-1)^{m-s}$, and for the third it is $(-1)^s$.

We take $X_t$ given by $L_0+tL_1$, divided by the positive gcd of its entries, with $t=2^u$ for positive integers $u$ tending to infinity. Here $u$ in the exponent is an iteration index. The functional $L_1$ is integral and supported on just three central monomials. The next step ensures that in the first cut $L_1(Q_{1,0})=0$ and all $L_1(Q_{1,s})$ with $s>0$ are nonzero.

## 2 · Choosing three coordinates

Let $q_{s,j}$ denote the coefficient of $b^j c^{m-j}$ in $Q_{1,s}$. With $z=b/c$ their generating function is
$$
 q_s(z)=(1-z)^{m-s}\sum_{l=0}^s\binom{s}{l}^2z^l .
$$
In particular $q_{s,0}=1$, and $q_{0,j}=(-1)^j\binom m j$. With outside coefficients zero we have
$$
 (j+1)^2 q_{s,j+1}+[2j(m-j)+m-s(s+1)]q_{s,j}
 +(m-j+1)^2q_{s,j-1}=0 .
 \tag{1}
$$
Indeed the inner sum $F$ satisfies $z(1-z)F''+[1+(2s-1)z]F'-s^2F=0$ by the consecutive binomial ratios. Substitute $F=(1-z)^{-(m-s)}q_s$ and multiply by $(1-z)^{m-s+1}$. The coefficients of $q_s'',q_s',q_s$ become $z(1-z)^2$, $(1-z)(1+(2m-1)z)$ and $m-s(s+1)+m^2z$, giving (1).

Set $h=\lfloor m/2\rfloor$. No $q_s$ has two adjacent zero coefficients, by backward recursion from (1). When $s>0$ its three coefficients at $h-1,h,h+1$ cannot be proportional to the corresponding coefficients of $q_0$. Otherwise subtract the two recurrences at $h$. This would force the middle coefficient to vanish and then the whole triple would vanish. The [Lean recurrence lemmas](lean/V88/GapPolynomial.lean) check this implication.

Use
$$
 L_1(P)=q_{0,h}p_{h-1}-q_{0,h-1}p_h
   +w(q_{0,h}p_{h+1}-q_{0,h+1}p_h).
$$
For each $s>0$ at most one $w$ fails. Choose any successful integer among $1,\ldots,m+1$. The first cut then has the asserted pattern.

## 3 · Why the other cuts barely change

Take $m$ large enough that $d_*=\lfloor m/2\rfloor-1\ge1$. In the second and third cuts $Q_{J,s}$ contains respectively $b^{m-s}$ and $c^{m-s}$. Therefore $L_1(Q_{J,s})=0$ for $s<d_*$. By (1) of [the spectra note](threespectra.md), the fraction of dimensions in the remaining spaces is
$$
 \tau_m=\frac{\binom{2m}{m-d_*}^2}{\binom{2m}{m}^2}
       \le e^{-d_*^2/m}.
$$
Indeed the unsquared ratio is the product over $i=1,\ldots,d_*$ of $1-(2i-1)/(m+i)$. Bound $1-u\le e^{-u}$ and use $m+i\le2m$.

Each eigenvalue is affine in $t$, and none is identically zero by §1 and §2. The same holds for all allowed entries. Thus all three ranks equal $N$ and the support is maximal for all sufficiently large $t$. Dividing by the gcd costs only a bounded factor at fixed $m$. In fact $L_0,L_1$ have independent tables, and this gcd divides every two-by-two minor of the table with these two columns, by eliminating $t$. Use a fixed nonzero minor. This argument also applies to the sign-preserving variant.

## 4 · Height versus all prime losses

For cut 1 the determinant has degree $N-N_0$ in $t$, with nonzero leading coefficient. In particular
$$
 h(X_t)\ \ge\ \frac{1-N_0/N}{m}\log t-O_m(1),
 \qquad
 N_0/N=1-\left(\frac{m}{m+1}\right)^2.
$$
Only a fixed set of primes can cause rank loss in that cut. Its eigenvalues are either constant or a fixed integer times a power of two. Include 2, the primes of the fixed coefficients, and the exceptional primes from the basis changes and the gcd. At this finite set every primitive matrix has rank at least one, so the total contribution to $r$ across all three cuts is $O_m(1)$.

For cuts 2 and 3, at any other prime $p$ the lost fraction $u_p$ of rank is a sum of $N_s/N$ over vanishing **varying** eigenvalues. The constant nonzero eigenvalues cost only fixed exceptional primes. Thus $u_p\le\tau_m\le1/2$ for large $m$. Since $-\log(1-u_p)\le2u_p$, multiply by $\log p$ and sum. Each varying eigenvalue is an integer of size $O_m(t)$, so the sum of $\log p$ over its prime divisors is at most $\log t+O_m(1)$. This counts even simultaneous vanishing at a prime correctly. The two cuts therefore give
$$
 r(X_t)\le O_m(1)+\frac{4\tau_m}{\log N}\log t .
$$
For any
$$
 q<\frac{(1-N_0/N)\log N}{4m\tau_m}
$$
there can be no bound $h\le C+qr$, even with a constant depending on $m$. As $\log N/m\to4\log2$, the excluded factors grow at least exponentially in $m$. [The sign-preserving version](pencilsigns.md) gives another failure with a different lower bound on $h$.

The proof fixes $m$ first. There is no assumption that the finite exceptional sets of primes are uniform in $m$.
