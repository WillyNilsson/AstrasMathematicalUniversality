# V88 · The two boundary pairings

[Main comparison](linearspan.md) · [A stronger full-support example](pencil.md)

Write $\Omega$ for the matrix of exterior pairing of two $m$-subsets on $2m$ colors. It is zero except on complementary subsets, where it is their wedge sign. It is a signed permutation with $\Omega^\top=(-1)^m\Omega$. Use
$$
 X_{ijkl}=\Omega_{ij}\Omega_{kl}+t\,\Omega_{ik}\Omega_{jl},\qquad t=2^b,\ b\ge1 ,
$$
where $b$ is an integer. Each summand before weighting is, up to sign, an element of [the linear span](wordline.md). For the first take the four original vectors to be $e_1,e_1,e_2,e_2$ and for the second interchange the two middle inputs. The array is primitive, as an entry can select just the first term. Its table is the sum of two different powers with complementary product vectors $(0,1,1)$ and $(1,0,-1)$ up to scalar factors. For $m\ge2$ its first flattening in the word table has rank two, as [the corresponding minor](lean/V88/WordLine.lean) shows.

Set $D=\binom{2m}{m}$, $N=D^2$ and $u=\operatorname{vec}\Omega$. Multiplication by signed permutations gives the three matrix forms
$$
 t I+uu^\top,\qquad I+t uu^\top,\qquad I+t\,\mathrm{Swap}.
$$
Indeed $(\Omega\otimes\Omega)u=u$ by orthogonality. In the last cut the two terms differ by exchanging the two input letters. Since $u^\top u=D$, the first two determinants are $t^{N-1}(t+D)$ and $1+tD$. See [the determinant updates](lean/V88/PairUpdate.lean). The last matrix has eigenvalues $1+t,1-t$ with multiplicities $D(D+1)/2,D(D-1)/2$. All rational ranks are full. Thus $h\ge\log(t)/m$.

At 2 the first rank is one and both others are full. At odd primes the first two ranks drop by one only at divisors of $t+D,1+tD$ respectively, by the rank-one update. In the third cut, a prime dividing $t+1$ leaves rank $D(D-1)/2$, and a prime dividing $t-1$ leaves rank $D(D+1)/2$. They are disjoint sets of odd primes. With $e=\log(N/(N-1))$ the bound $\log\operatorname{rad}(n)\le\log n$ gives
$$
 r\le\log2+
 \frac{e(\log(t+D)+\log(1+tD))+
 \log(2D/(D-1))\log(t+1)+\log(2D/(D+1))\log(t-1)}{\log N}.
$$
Consequently $\limsup_{b\to\infty} mr/\log t\le m(\log4+3e)/\log N$, tending to $1/2$ as $m\to\infty$. For any $q<2$ positive and all sufficiently large $m$, $h-qr$ is unbounded on these examples.

Many coefficients of this pencil vanish. [The stronger result](pencilsigns.md) keeps maximal support, the permitted signs and full rank, and rules out any fixed positive factor.
