# V88 · Which primes force rank one?

[Statement and notation](marks.md) · [Global tail](marktail.md)

## 1 · A compression of one exterior power

For $J=1,2,3$ respectively use
$$
 (x,y)=(b,c),\quad (a,c),\quad(-a,b),\qquad M=y-x=M_J .
$$
Up to signed permutations at the two sites the full integer matrix of [the cut](marks.md) is the balanced submatrix of
$$
 \bigwedge\nolimits^n(A\otimes I_n),\qquad
 A=\begin{pmatrix}1&1\\ x&y\end{pmatrix}.
 \tag{1}
$$
Balanced means that the subset used on each side contains $m=n/2$ elements from each of the two coordinate families.

Here are details on the normalization. Order the paired inputs first, which only changes a sector by a constant sign. If $B$ has the first two vectors as its columns and $C$ the other two, multiply by $B^{-1}$ and expand along the selected identity columns. This gives the minors of $B^{-1}C$ indexed by the complements of the two first subsets and the other two subsets, times $\det(B)^n$ and a sign depending on the first subsets. By transposition or row and column permutations we may use the first row and then the second in either order. Scaling rows and columns by nonzero scalars multiplies every balanced minor by their product to the power $m$.

For $J=1$ the result is immediate. For $J=2$ the matrix in the new frame is $\left(\begin{smallmatrix}-1&-a\\1&c\end{smallmatrix}\right)$. Transpose, change the sign of the first column and use the even length for overall signs. For $J=3$ we obtain $c^{-1}\left(\begin{smallmatrix}-b&a\\1&1\end{smallmatrix}\right)$. The factor $c^{-n}$ cancels $\det(B)^n$. Interchange the rows, change the sign of the second row, then interchange columns. This proves an identity of integer matrices up to signed permutations. The use of a rational inverse does **not** presume that this inverse is a free local operation at a prime dividing the determinant.

## 2 · Integral blocks and rank-one detection

Order the indices within the two wedge bases by color. A nonzero minor must have equal row and column occupancy in each color. Fix a pattern with $h$ double colors, $h$ empty colors and $2s=2(m-h)$ single colors. On this block the matrix is
$$
 M^h\left.A^{\otimes 2s}\right|_{\text{balanced rows and columns}} .
 \tag{2}
$$
The signs from changing wedge order are row and column signs. In the single colors take row and column sets $U,V$ of size $s$ for the second letter. The entry after removing $M^h$ is $x^{s-|U\cap V|}y^{|U\cap V|}$. There are $\binom{n}{h}\binom{n-h}{h}$ patterns of this kind. In particular $h=0$ supplies entries $x^m,y^m$, which are coprime. The matrix is primitive.

Let $G_2$ be the gcd of the two-by-two minors. The Smith entries of $A$ over $\mathbb Z$ are $1,M$. For the full exterior power in (1), the entries of an equivalent diagonal are $M^j$ with multiplicities $\binom{n}{j}^2$, $0\le j\le n$. Indeed the integral changes of basis and their inverses induce integral changes on exterior powers. There is only one entry at $j=0$, so $M\mid G_2$ by Cauchy–Binet.

The $h=m$ part has at least two blocks containing the scalar $M^m$, so $G_2\mid M^{2m}$. Using one entry each from $h=0$ and $h=1$ gives $G_2\mid Mx^{2m-1}$ since cross-block entries vanish. Since $\gcd(x,M)=1$, we have $G_2=M$. This includes $m=1$. See [the final divisibility argument](lean/V88/MarkedProduct.lean).

Thus reduction has rank one exactly at primes dividing $M$. The cost of the second Smith entry is exactly $\operatorname{ord}_p M$ in the unit normalization. To see the other behavior already at $m=1$, the two outer blocks are $M,M$ and the middle block is $\left(\begin{smallmatrix}y&x\\x&y\end{smallmatrix}\right)$. The absolute determinant is $M^3|x+y|$. The factor $x+y$ gives extra primes. If $x+y=0$ even the rational rank is smaller than the full size. The arguments below use the **actual rank**.

## 3 · Survival at every other prime

Let $N=\binom n m^2$ be the matrix size, $R$ its rational rank and $R_p$ its rank over $\mathbb F_p$. Then
$$
 \frac{N}{m+1}\le R_p\le R\le N\qquad(p\nmid M).
 \tag{3}
$$
The same lower bound holds directly in characteristic zero.

Over either field take a single-color block (2). For each noncrossing perfect matching of the $2s$ slots put a copy of $e_1\otimes e_2-e_2\otimes e_1$ across each matched pair in order. This tensor is supported on balanced words, and applying $A$ on both slots of any pair scales it by $M$. Thus the compressed block acts by $M^{h+s}=M^m$ on each such vector, nonzero in the indicated fields.

These vectors are independent in all characteristics. With $1<2$, the lexicographically first word has ones at openers and twos at closers, with coefficient one. This word reconstructs the noncrossing matching by the last-opened rule. The distinct first words give triangular independence, also in characteristic two. Their count is the Catalan number $\binom{2s}{s}/(s+1)$ by the ballot reflection argument. This is at least the block size divided by $m+1$, including for $s=0$. Sum the estimates over blocks.

In particular $R\ge4^n/(n+1)^3$ by the central binomial lower bound. Unlike a statement at a fixed prime, (3) will control the logarithmic rank ratios **uniformly** over the extra primes.
