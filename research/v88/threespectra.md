# V88 · Simultaneous eigenvalues for each of the three cuts

[Setup](linearspan.md) · [Linear functionals on binary forms](wordline.md) · [Examples](pencil.md)

## 1 · Statement

Set $a=c-b$. For the three cuts take respectively
$$
 (M,x,y)=(a,b,c),\quad (b,a,c),\quad(c,-a,b).
$$
Define binary forms of degree $m$ by
$$
 Q_{J,s}=M^{m-s}\sum_{l=0}^s\binom{s}{l}^2 x^{s-l}y^l,\qquad 0\le s\le m .
$$
For a fixed cut use the signed row and column permutations of [the integral block proof](markrank.md). The resulting square matrices in the **entire** linear span are simultaneously diagonalizable over $\mathbb Q$. If the array is obtained by the coefficient functional $L$, its diagonal entries are
$$
 L(Q_{J,s})\quad\text{with multiplicity}\quad
 N_s=\binom{2m}{m-s}^2-\binom{2m}{m-s-1}^2 .
 \tag{1}
$$
Use zero for a binomial with negative lower argument. These are eigenvalues in the chosen signed frames, which can differ on the two sides. Only ranks and absolute determinants of the original matrices are inferred here.

## 2 · An explicit common basis

The integer block identity in [markrank](markrank.md) is polynomial in $a,b$ and thus holds identically, even at a degenerate specialization. A block with $h$ double and $h$ empty colors acts by $M^h$ times the compression of $A^{\otimes 2l}$ to balanced binary words, with $l=m-h$ and $A=\left(\begin{smallmatrix}1&1\\ x&y\end{smallmatrix}\right)$.

Take $j$ disjoint pairs among these $2l$ slots. Put $e_1\otimes e_2-e_2\otimes e_1$ on every pair. On the other $2(l-j)$ slots use the sum of all balanced words. The resulting vector is an eigenvector. The pairs contribute $M^j$. On the remaining slots every balanced output has the same coefficient. If $s=l-j$, summing over the overlap of its $s$ second letters with the input second letters gives $\sum_{u=0}^s\binom{s}{u}^2 x^{s-u}y^u$. Including $M^h$ gives exactly $Q_{J,s}$.

Here is a count proving completeness over $\mathbb Q$. For each $j$ choose as right endpoints $b_1<\cdots<b_j$ with $b_i\ge2i$. They can be matched to distinct smaller unused points by greedy choice in that order. The number of choices is $\binom{2l}j-\binom{2l}{j-1}$ by the ballot reflection argument. Each matching with pairs $(a_i,b_i)$ gives a polynomial $\prod_i(X_{b_i}-X_{a_i})$ whose coefficient vector on squarefree monomials of degree $j$ has a distinct greatest monomial, ordered by largest differing index. Thus these vectors are independent. Evaluating on indicator vectors of $l$-subsets gives the eigenvectors above, up to a common sign for each vector.

This evaluation is injective on the squarefree homogeneous degree-$j$ space. Indeed the upward map from $k$-subsets to $(k+1)$-subsets sends each basis vector to the sum of its supersets. With downward map its transpose, direct counting gives $DU-UD=(2l-2k)I$ on level $k$. Taking inner products proves injectivity for $k<l$. The composite from $j$ to $l$ is the evaluation map times $(l-j)!$. This is a characteristic-zero step.

For different $j$ the eigenvalue polynomials are distinct. At $M=y-x=0$ the sum factor is $\binom{2s}{s}x^s$, nonzero as a polynomial on the line. The vanishing orders thus distinguish the exponents. Specialize once away from all coincidences to see independence across $j$. The dimensions sum to $\binom{2l}l$, proving completeness. The eigenvectors are independent of $b,c$, so linear combinations have the same eigenbasis.

Summing the multiplicity across block patterns gives (1). Indeed
$$
 \sum_h\binom{2m}{h}\binom{2m-h}{h}\binom{2m-2h}{m-h-s}
   =\binom{2m}{m-s}^2
$$
counts two subsets of sizes $m-s,m+s$ according to intersection size $h$. Subtract the same expression for $s+1$.

## 3 · Reduction

At fixed $m$ clear denominators in the common bases and their inverses. Away from the **fixed finite** set of primes involved, each matrix has modular rank equal to the sum of $N_s$ over its nonvanishing eigenvalues modulo that prime. If a family of integral arrays is divided by a variable gcd, primes dividing that gcd need separate control. In [the examples](pencil.md) the gcd divides a fixed nonzero integer. At every exceptional prime a primitive array still has positive rank, so its contribution to (1) of [the comparison](linearspan.md) is at most $\log p$ per cut, uniformly in the parameter for that fixed length.

The spectral computation is a direct count. It uses standard alternating tensors and subset incidence maps. There is no claim of novelty for this diagonalization.
