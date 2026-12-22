# V88 · The fixed-price estimate on the boxes

**Status.** Hand proof of [individual (4)](individual.md). The geometry and the choice of a price are in [boundary](boundaryprice.md), the code and its ideal arrays in [dualgrid](dualgrid.md). Compare [ATG §8.2][atg]. We average directly over finite masks on the ports. An auxiliary complex parameter estimates the small error. It changes no coefficient in the arithmetic construction.

## 1 · A second moment for arbitrary tile substitutions

Take the $n=tR^r$ tiles from dualgrid. At each tile port independently choose a uniform permutation of each digit and an independent uniform sign for each whole symbol. The permutations could also be independent uniform cyclic shifts per digit. Apply the same choices to that tile in every term of a multilinear expansion. The checks are fixed. Write $\mathcal N_\omega(X)$ for the contracted array with the same tensor $X$ on every tile and choices $\omega$.

For arbitrary complex coefficients,
$$
 \mathbb E_\omega\|\mathcal N_\omega(X)\|_2^2
  = |\operatorname{supp}B|\left(\frac{\|X\|_2^2}{|C|}\right)^n .
\tag{1}
$$
In the square at a given exterior word, if two assignments differ on a connected symbol, one sign on that port occurs exactly once. Its average is zero. For identical assignments the permutations make the input tuple of a tile uniform, independently across tiles, giving a factor $\|X\|_2^2/\prod_j |A_j|$ per tile. Summing the assignments with all exterior words amounts to taking an arbitrary word of $D$ at each check, giving $|D|^{tM}$ choices. As $|C||D|=\prod_j|A_j|$, the remaining factor is $|D|^{t(M-R^r)}$, the support size in [dualgrid §4](dualgrid.md). This proof needs no independence between two different terms of the expansion. It also avoids treating a port with traffic in both directions as a one-way matrix.

## 2 · Keep only a prescribed number of ordinary errors

Use the cutoffs $a,u$ in [individual §3](individual.md) under the strict assumptions there. At each embedding $z$ estimate the polynomial
$$
 f_{\omega,z}(t)=\mathcal N_\omega\big((Y-L)_z+tL_z\big).
$$
Here $t$ is a complex variable independent of the integer copy count. With the norm of the Hilbert space of random exterior arrays, (1) gives the bound $|\operatorname{supp}B|^{1/2}M_z(r_z)^n$ on the circle of radius $r_z$. The coefficient of degree $k$ therefore has norm at most this bound times $r_z^{-k}$. One may use the finite Fourier formula on $n+1$ equally spaced points on that circle.

Discard the terms with $k>an$ at $t=1$. The sum $E$ discarded is defined **over $K$** as a sum of the actual expansion terms. Its root mean squared Frobenius norm at $z$ is at most
$$
 (n+1)|\operatorname{supp}B|^{1/2}
 \exp\big(n(\log M_z(r_z)-a\log r_z)\big).
$$
One choice works at every infinite place with an extra factor at most $\sqrt{\#\{z:z\mid\infty\}}$. Sum the squares divided by their respective bounds squared, then choose a realization no larger than the mean. Frobenius controls the absolute sum here up to $\exp(O(n/R))$ by the exterior size. Thus
$$
 \|E\|_{1,z}\le\exp(ne_z+o(n)).
$$
The ideal boundary for these same choices satisfies [dualgrid (2)](dualgrid.md).

## 3 · Keep only a prescribed number of divisible errors

In the retained terms expand $Y-L=Z+G$. Discard every word with more than $un$ occurrences of $G$. Its sum $V$ is in the fractional ideal
$$
 \mathfrak j_n=\mathfrak a^{k_n}\mathfrak b^{-(n-k_n)},
 \qquad k_n=\lfloor un\rfloor+1.
$$
This follows term by term since every $G$ is in $\mathfrak a$, every other letter is in $\mathfrak b^{-1}$ and the contractions have integer coefficients. The log norms per tile of $\mathfrak j_n$ and $\mathcal O_K+\mathfrak j_n$ converge respectively to $g$ and $g_-$ in [individual (5)](individual.md). All resulting arrays have absolute sum at most $\exp(O(n))$ at each embedding by the product bound for the absolute sum, fixed input formats and $O(n)$ checks. With $A$ the remaining sum, $B=A+E+V$. By [boundary (2)](boundaryprice.md),
$$
 nw\le H(B)\le H(A)+o(n),\qquad A\ne0 .
\tag{2}
$$
If $G=0$, use only §2 and set $V=0$. There is no denominator cost.

## 4 · Evaluate the retained sum in that one geometry

Fix the counts of $Z,L,G$ among the $t=R^3$ parallel tiles at each individual center. For that count vector, perform the sums over orders **at each center before the contraction**. There are at most $\exp(t\mathcal H(p(o)))$ words there for its own proportions $p(o)$. Local sign and permutation matrices preserve all values. The checks are colocated, of price zero. The ordinary sum inequality at width $\Delta$ and translation invariance therefore bound the value for this count vector by
$$
 \sum_o t\left(\sum_i p_i(o)H(i)+\Delta\mathcal H(p(o))\right).
$$
Zero terms may be omitted. By concavity of entropy and the two total cutoffs this is at most $n\mathcal B_F(a,u)$, since $H\le F$. Only the last inequality uses the possibly nonminimal price $F$.

Now combine at most $(t+1)^{3R^r}$ count vectors on the exterior. Its width $O(R)$ gives an additional cost $O(R^{r+1}\log(t+1))=o(n)$. This order of summation avoids charging all word choices at the exterior width. Divide (2) by $n$ and send $R\to\infty$. This proves (4), including nonvanishing of $Z$ since every remaining term uses it. At a limit of qualifying cutoffs the conclusion follows by taking a subsequence of maximizing probability triples. The permitted support of the triple is closed for fixed arrays.

## 5 · Orthogonality and an exact check on sharpness

In the one-embedding case with $G=0$ and $L\perp Z$, write $a=\|L\|_2^2/\|Y\|_2^2<1$. Then (2) of [individual](individual.md) allows the cap $a$, by limits from above. If $Y$ is the identity matrix and $Z,L$ retain complementary sets of $s$ and $d-s$ diagonal entries, the fractions $1-a=s/d$, $a=1-s/d$ give
$$
 (1-a)\log s+a\log(d-s)+\mathcal H(1-a,a)=\log d.
$$
No smaller cap works in (4) for this example. The derivative in the second fraction $p$ is $\log((d-s)(1-p)/(sp))$, strictly positive below $a$. This sharpness refers to the constrained-entropy statement. At $d=2,s=1$ the original cutoff $\log_2(1+3/\sqrt2)$ exceeds one. The new cap is exactly $1/2$.

[atg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=28
