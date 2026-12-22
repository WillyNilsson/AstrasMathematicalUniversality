# How much height buys one fewer group of columns?

[Determinant proof](volumeproof.md) · [Matching construction](volumepack.md) · [Lean and checks](volumechecks.md)

**Main point.** On two examples from [Eto v2, §§7–8 and Remark C.16][eto], fixed-order diagonal certificates have a quantitative tradeoff. Their cost in shared terms is still exponential at linear height, even with both errors. At larger heights the two errors can cooperate to save an arbitrarily large factor. A single term becomes possible at height of order the precision times the alphabet size.

## 1 · What is being measured

Take $n\ge2$ copies, $N=2^n$, integer precision $k\ge n$ and a height limit $H\ge0$. Use the four indices in the order $a,a',b,b'$. A certificate for a source $U$ is

$$
 X_N = \sum_{s=1}^m (D_{s,1}\otimes D_{s,2}\otimes D_{s,3}\otimes D_{s,4}) U^{\otimes n}
      + 2^k Z + E,\qquad Z\text{ integral},\qquad |E|_{\max}\le 2^{-k}.
$$

Here $X_N(i,j,x,y)=[i=j][x=y]$. Each $D$ is a diagonal matrix on words in the **fixed order**, with dyadic entries of absolute value and reduced denominator at most $2^H$. Grouping like sites is understood. Write $m_U(n,k,H)$ for the minimum positive count, with infinity allowed. This is the diagonal specialization of [Definition 4.1][def]. A constant exchange of 0 and 1 throughout a wire is harmless if used also for the target.

The two main sources are

* $T_{-1}(i,j,x,y)=[i=j][x=y]\,(-1)^{ix}$ at one bit, after the fixed bit exchange in [the signed construction](walsh.md).
* $W'_2=X_2+2(e_{0101}+e_{1010})$ in [Remark 7.14][pair], already in the convention of that remark.

For either source, uniformly for **all** the displayed $n,k,H$, put $B=\max(1,Nk/(k+H))$. Then

$$
 \boxed{\quad B/32\ \le\ m_U(n,k,H)\ \le\ 17 B.\quad}
$$

Constants are intentionally loose. For $k=cn$ and $H=Kn$ with $c\ge1,K\ge0$ fixed this is order $2^n$. For $H$ comparable to $nk$ it is order $2^n/n$. One term is achievable at $H=(2k+n+1)N$, and any one-term solution requires $H\ge k(N/32-1)$.

## 2 · Other coefficients

Replace $-1$ by **any fixed integer** $\kappa\ne0,1$ in the first source, and let $b=\lceil\log_2|\kappa|\rceil$.

* If $k\ge(2b+3)n$ and $H\ge 2k+bn+1$, the same two-sided estimate holds. The lower bound needs no minimum $H$.
* Already for $k\ge n$ and $r=\lfloor n/(2b+3)\rfloor\ge1$, the lower bound is $2^r k/(4k+8H)$. This excludes subexponential diagonal counts at every fixed linear height. The rate in this second statement need not be sharp.

The [finite determinant inequalities](volumeproof.md) also apply to real maps with the same absolute size bound and arbitrary denominators. The [upper construction](volumepack.md) uses actual dyadic maps.

## 3 · Why both errors matter

At $\kappa=-1$, $k>n$ and zero real error, the fixed-order count is exactly $N$ even allowing arbitrary coefficient sizes, by [Eto, Remark C.16][eto] or [the direct inverse proof](walsh.md). With both errors, a large *constant* multiple of $n$ in the height can save any fixed factor in that count. At precision proportional to $n$ this leaves the exponent unchanged. By contrast [independent reorderings across summands](walsh.md) can halve the exponent with coefficients of magnitude one.

Eto [Appendix B.1(c)][height] already explains collapse without a height bound by a density argument and gives a determinant obstruction for an identity matrix at linear heights. Here the packing uses only two diagonal legs, gives finite costs, and pairs with lower bounds for the two specific inputs. No conclusion about dense maps, the exact lifting question (Ex) or the full arithmetic comparison follows. In particular $W'_2$ and $W_2$ are equivalent under general local relabelling, but the fixed coordinates matter to this result.

[eto]: https://hexagonmath.org/pdf/2612.04265v2#page=62
[def]: https://hexagonmath.org/pdf/2612.04265v2#page=15
[pair]: https://hexagonmath.org/pdf/2612.04265v2#page=36
[height]: https://hexagonmath.org/pdf/2612.04265v2#page=50
