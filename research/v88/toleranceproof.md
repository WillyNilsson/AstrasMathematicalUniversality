# V88 · Divisibility before the norm estimate

[Statement](tolerance.md) · [Codes](tolerancecode.md) · [Formal scope](tolerancechecks.md)

Use the fixed input $D=T+L+G$ and $u,p,w,\Delta$ of [§1](tolerance.md). In formulas on words order the letters as $0=T,1=L,2=G$. Each zero tensor has weight zero. This proof assumes the ordinary flat laws including the sum law, [Eto v2, Theorems 3.4, 3.5 and A.11][eto] on width, spectral addition, joint convexity and translation invariance, and **either** (Err) **or** the unbounded sequence of good sizes for (5). We prove the finite test for this same flat without selecting any minorant.

## 1 · Three parts of the expansion

For a length $n$ word let $N_i$ be the count of letter $i$. Use a real $a$ and $b>0$. Divide the words into

| Set | Rule |
|---|---|
| High | $N_2\ge bn$ |
| Few | $N_2<bn,\ N_0<an$ |
| Many | $N_2<bn,\ N_0\ge an$ |

For a nonnegative vector $v$ write $P(S,v)=\sum_{\omega\in S}\prod_j v_{\omega_j}$. First show that the two bounds
$$
 P(\mathrm{Few},u)\le\rho^n,\qquad P(\mathrm{Many},p)\le\rho^n \tag{6}
$$
cannot both hold for every $n$ at any fixed $0\le\rho<1$. In fact it suffices to rule them out for all sufficiently large $n$. We can increase $\rho$ to be strictly positive.

If (1) fails, there are $x\le0,z\ge0$ and $a$ such that
$$
 e^xu_T+u_L<e^{ax},\qquad e^zp_T+p_L<e^{az}.
$$
Choose $y,y'\le0$ sufficiently negative, then $b>0$ sufficiently small that both
$$
 e^{-ax-by}(e^xu_T+u_L+e^yu_G),\qquad
 e^{-az-by'}(e^zp_T+p_L+e^{y'}p_G)
$$
are less than 1. The $n$th powers bound the masses in (6). In the first sum multiply by $\exp(x(N_0-an)+y(N_2-bn))\ge1$ and extend to all words. In the second use $z,y'$ in exactly that argument, with the opposite cutoff on $N_0$. Thus the impossibility of (6) gives (1). See [FirstTest](lean/V88/FirstTest.lean).

## 2 · Paired changes of signs and order

Fix $m\ge1$ and use $\ell$ parallel copies of the $m$ by $m$ grid in [the earlier construction](deepproof.md), one letter per cell of each copy. Write $n=m^2\ell,\ Q=q^{m\ell}$. Match the right and top outputs to the next left and bottom inputs. With $D$ throughout, every strand passes straight through, giving $D(Q)$ after grouping the $m\ell$ external strands on each side.

At each occurrence independently, choose a uniform cyclic shift of each of the two alphabets and an independent fair sign per symbol of each alphabet. Use the same change at both ends of a strand through this cell. Thus $X$ as a matrix from two inputs to two outputs changes by conjugation by a product of two signed permutations. The action fixes $D$, preserves $F$ and preserves the ideal $2\mathbb Z$. Use the **same choice** for all words.

Process cells in an order increasing along both directions. Each step reads two active coordinates of a state, passes the others through and writes two outputs. The original boundary input is also a passive coordinate. For any vector $v$ and a fresh change on a single gate,
$$
 \mathbb E\|\widetilde X v\|_2^2=\frac{\|X\|_F^2}{q^2}\|v\|_2^2.
$$
Indeed output signs and shifts preserve the sum of squares. The products of input signs average to zero on every two different input pairs, since at least one sign occurs only once. The two shifts make each surviving column uniform. Sum also over all passive coordinates. This works over the complex numbers by applying it to real and imaginary parts for real gates, or by the same expansion with conjugates for complex gates.

Start from the identity on the register of $2m\ell$ initial wires, of Frobenius norm $Q$. Iterate the conditional second moment. Each word gives an output of mean squared norm $Q^2\prod_j u_{\omega_j}^2$. By Cauchy–Schwarz the sum of the norms over Few has expectation at most $QP(\mathrm{Few},u)$. Choose one realization with at most that sum. The combined Few contribution $E_\ell$ therefore has every entry at most $Q\rho^n$ in absolute value. No independence across words was used.

For High **first fix the entire set of $G$ positions**. Sum over the other letters. At those remaining positions the gate is now $T+L=D-G$, integral even after the changes. Thus the High contribution $V_\ell$ lies in $2^{\lceil bn\rceil}\mathbb Z$ entrywise by multilinearity. There is no reason for the individual words of High to be integral. This is the order of summation in [the AAC source][aac].

Let $A_\ell$ be the Many sum. We have
$$
 D(Q)=A_\ell+V_\ell+E_\ell,\qquad
 \|E_\ell\|_\infty\le Q\rho^{m^2\ell}.
 \tag{7}
$$
Take $m$ fixed large enough that $q^7\rho^m\le1$. Then $\|E_\ell\|_\infty\le Q^{-6}$. The diagonal parity gives $A_\ell\ne0$. All its entries are rational. Each word uses at most $q^{2n}$ paths per boundary assignment. With $C$ the maximum of 1 and the absolute entries of the three letters, $\|A_\ell\|_\infty\le(3q^2C)^n\le Q^K$ for a fixed $K$ since $m$ is fixed. These size estimates concern real magnitude only.

## 3 · Pay for additions where they occur

Fix $0<g<1$ and put $r=g/m$. Use a cell centered at $(s_i,s_j)$ with $s_j=(2j+1-m)r$ and ports displaced by $\pm re_1,\pm re_2$. Interior ports then coincide as required. At each center group the $\ell$ layers by their counts of the three letters. There are at most $(\ell+1)^{3m^2}$ global count vectors. For one retained count vector the allowed orders at the different centers are independent. Multilinearity permits forming each local sum **before** contracting.

At a center with counts $k_i$ the cost of the local sum is at most
$$
 r\ell w+r\Delta\log\left(\binom{\ell}{k_0,k_1,k_2}\prod_i p_i^{k_i}\right).
$$
Omit zero products and zero sums, with $0^0=1$. Indeed the cost of each word is at most $r\sum_i k_i F(i)$ by translation invariance and convexity on scaling from the coincident placement. Addition of $M$ terms of bounded cost adds at most $r\Delta\log M$ by restricting from a direct sum at this support. The product over centers of the quantities in parentheses is the mass of precisely this class, at most $P(\mathrm{Many},p)\le\rho^n$.

Attach the outside ports to the corresponding unit-axis sites by independent equality wires. The charge is
$$
 4\ell\log q\sum_{j=0}^{m-1}\sqrt{(1-g)^2+s_j^2}
 \le m\ell\log q\left(4(1-g)+\frac{2g^2}{3(1-g)}\right)
$$
as in [the connector calculation](deepproof.md). All subsequent contractions are local. Sum the count vectors at the external width $\Delta$. Together these estimates give
$$
 F(A_\ell)\le4\log Q+
 m\ell\left(g\Delta\log\rho+\frac{2g^2}{3(1-g)}\log q\right)
 +3\Delta m^2\log(\ell+1). \tag{8}
$$
Choose $g>0$ small enough to make the bracket strictly negative. First $q,\rho,m,g$ are fixed, then $\ell$ grows. Thus $F(A_\ell)\le(4-c)\log Q$ for a fixed $c>0$ and all sufficiently large $\ell$. Equation (7) divided by 2 contradicts (Err) with $\epsilon<c$.

For the other starting assumption let $P$ tend to infinity through any sequence of good sizes for (5). Choose $\ell=\lceil\log P/(m\log q)\rceil$. Then $P\le Q<q^m P$. Retain the same $P$ symbols on matching ends of the crossing. This projects (7) to a decomposition at $P$ and keeps the errors and the size bounds in sup norm. Its main term is still nonzero by parity, with price no larger than in (8). Its normalized Frobenius size is at most $P Q^K$, and that of the small error is at most $P Q^{-6}$. These meet (5) for all sufficiently large $P$. The gap $c\log Q$ exceeds the allowed $O(\log\log P)$ loss even after the bounded change of log size. This contradicts (5) as well.

## 4 · Keeping the inner product

For (2), repeat §1 with $M(x)$ replacing $e^x u_T+u_L$ in the first factor. Keep the Many bound. The Few mass itself may now be too large. Instead insert $L+vT+hG$ at every gate, with the same random choices as in §2. The resulting array is a two-variable polynomial with coefficients in the Hilbert space of random boundary arrays with mean squared Frobenius norm. On $|v|=e^x,\ |h|=e^y$ its norm is at most
$$
 Q\big(M(x)+e^y u_G\big)^n
$$
by the iterated gate identity. The coefficient of $v^i h^j$ sums exactly the words with $N_0=i,\ N_2=j$. Its norm is at most this bound times $e^{-ix-jy}$ by Cauchy's formula, or by the discrete Fourier sum at $n+1$ points on each circle. The sum over Few has norm at most
$$
 Q(n+1)^2\big[e^{-ax-by}(M(x)+e^y u_G)\big]^n.
$$
Increase the common exponential base slightly while keeping it below 1. The polynomial factor is then absorbed for all sufficiently large $n$. Choose one realization as before. The actual discarded sum is still rational, and §§2–3 apply unchanged. Only the estimate used complex coefficients.

[eto]: https://hexagonmath.org/pdf/2612.04265v2
[aac]: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/Framework/TensorValuations/LabelSpaceGeometry/FlatProdSum.lean#L144-L159
