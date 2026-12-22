# V88 · Sending two terminals far away

**Status.** Hand lemmas for the square test in [Eto v2, Theorem 7.13 and Remark 7.14][eto]. The test asks whether reduction modulo two to two crossing wires already forces the maximal value under purely geometric axioms. The [application](fusion.md) improves the lower bound on the specific example $W'_2$. This argument works with preflats. It does not use a Liouville estimate, a modular axiom, a sum law or homogeneity.

## 1 · A limit that counts the horizontal contribution

Let $F$ be any rational preflat in [Eto Definition 3.2][pre]. All logarithms in this note and [fusion](fusion.md) are to base two, and divide $F$ by $\ln 2$ to use these units. The sites are
$$
 a=(-1,0),\quad a'=(1,0),\qquad b_R=(0,-R),\quad b'_R=(0,R).
$$
By a fixed Euclidean change of coordinates and precomposition of $F$ these sites can be put in any common orientation. No invariance of $F$ under rotations or translations is needed.

Write $T=(T_{ij})$ as a matrix with horizontal indices $i,j$ and entries that are $d\times d$ matrices in the vertical indices. Treat $T_{ij}$ as a map from $b_R$ to $b'_R$, using rational bases to represent every tensor as an array. Let $F_R$ denote evaluation at these four sites. Write
$$
 e(T)=\lim_{R\to\infty}\big(F_R(T)-2R\log d\big).
\tag{1}
$$
This limit exists in the extended reals for every nonzero $T$. Moving the two vertical indices farther out by $\delta$ increases $F_R$ by at most $2\delta\log d$, by supplying the two wires and contracting. Thus the expression decreases. Consequently
$$
 F_1(T)\ge 2\log d + e(T).
\tag{2}
$$
An invertible vertical slice obtained by fixing $i,j$ gives $e(T)\ge0$. If both horizontal alphabets have size $q$, bringing a tensor out from the center on four wires gives $e(T)\le2\log q$. An invertible horizontal matrix of scalars with $d=1$ has $e(T)=2\log q$ by restriction in both directions. We only need finite values of (1) below.

## 2 · An extra operation at a horizontal endpoint

Let $L=(L_{kj})$ be any matrix with entries acting on a vertical space of dimension $D$. Suppose the horizontal alphabets match for the contraction. Define
$$
 (T\star L)_{ij}=\sum_k T_{ik}\otimes L_{kj}.
\tag{3}
$$
If the result is nonzero,
$$
 F_R(T\star L)\le F_R(T)+2\sqrt{R^2+1}\log D,\qquad
 \boxed{e(T\star L)\le e(T).}
\tag{4}
$$
Indeed send two independent $D$-wires from $a'$ to $b_R$ and $b'_R$. At $a'$ the local matrix with entries given by $L$ acts on $k$ and the two new indices to produce $j$. Group the indices at the vertical ends. The new vertical dimension is $dD$. The excess over its extra vertical cost is $2(\sqrt{R^2+1}-R)\log D$, tending to zero for fixed $D$. This argument allows noncommuting entries and arbitrary signs. Every $R$ refers to a finite tensor calculation.

## 3 · Passing to vertical diagonal blocks

Suppose all $T_{ij}$ are upper block triangular in fixed input and output bases with the same list of square block sizes $d_1,\ldots,d_s$. Write $T^{(r)}$ for the four-leg array in block $r$. Assume the blocks are nonzero and the values in (1) are finite on them. Then
$$
 \boxed{\quad e(T)\ \ge\ \sum_{r=1}^s \frac{d_r}{d}\,e(T^{(r)}),\qquad
 d=\sum_r d_r .\quad}
\tag{5}
$$
The blocks carry **no label at the horizontal sites initially**. Merely invoking a direct sum over all four sites would be incorrect.

First specialize the upper triangular array to its block diagonal. For instance give output block $r$ the weight $s-r$ and input block $l$ the weight $l-1$. The sum is $s-1+l-r$, minimal at $l=r$ among nonzero blocks. Taking the leading coefficient cannot increase a preflat. For clarity, for a tensor polynomial obtained by local polynomial maps, take $n$ copies with a common variable. Its leading tensor power can be obtained by interpolation with $O(n)$ evaluations in characteristic zero. The sum of that many images is supplied by the source power and a common label of that size on the fixed set of sites. Its cost is $O_R(\log n)$, which vanishes per copy. This needs no sum axiom.

In the $n$th power of the resulting block diagonal retain all words of one type $(n_1,\ldots,n_s)$. Their common word is a label at **both vertical sites**, with $C=n!/\prod_r n_r!$ values. Copy that word to $a$ and $a'$ in succession. The additional cost is at most
$$
 2\left(\sqrt{R^2+1}-R\right)\log C.
\tag{6}
$$
Indeed [OpenAI ETG Proposition 5.2][copy] supplies the copy at an extra site for the increment of the label price. Its proof works for a rational preflat by the interpolation argument just given. For each copy use the original two vertical sites as the sites carrying the common label, treating any previous copy as a spectator. A triangle with vertices $b_R,b'_R,a$ or $b_R,b'_R,a'$ has half-perimeter $R+\sqrt{R^2+1}$ and the original segment has length $2R$. Alternatively the weaker bound $4(\sqrt{R^2+1}-R)\log C$ suffices throughout, using two ordinary wires to supply each three-point label.

Here are details of this alternative, to isolate the exact geometry required. For a common label $h=0,\ldots,C-1$ on two sites supply the same index $\ell=0,\ldots,4C-4$ at those two sites and at the new site by two wires. Use interpolation in $\ell$ to impose $g=h+v_2-v_1$ with $g,v_1,v_2$ in the same range as $h$. Indeed extract degree $2C-2$ from the product of monomials of degrees $C-1-h+v_1$, $C-1-v_2$ and $g$ at the three sites. A weight at one site supplies the interpolation coefficients, with $0^0=1$. The original marked inputs remain. The further exponent $g^2-h^2-2h(v_2-v_1)$ splits into local weights and equals $(g-h)^2$ on the retained support. Shift each weight by a constant to make it nonnegative. Taking the lowest possible total weight forces $g=h$ and $v_1=v_2$. This yields the copied tensor times an independent $C$-wire between the original two sites. Apply to tensor powers before charging the label length, so $\log(4C^m-3)/m\to\log C$. A single copy therefore costs at most $(2\sqrt{R^2+1}-2R)\log C$ by the two-wire construction.

Once all sites know the word, permute the factors locally into a fixed order, keeping the word at the two vertical sites and discarding the other copies. The result is a product of the fixed block powers and an independent vertical $C$-wire. There is a local linear map taking every basis vector of a discarded word index to the scalar one. Using the weaker cost gives
$$
 n F_R(T)\ \ge\ \sum_r n_r F_R(T^{(r)})
       +[2R-4(\sqrt{R^2+1}-R)]\log C.
$$
Choose $n_r/n=d_r/d$ along multiples of $d$. Divide by $n$ and use the multinomial limit $\log C/n\to -\sum_r (d_r/d)\log(d_r/d)$. The entropy is exactly $\log d-\sum_r(d_r/d)\log d_r$. Subtract $2R\log d$, then let $R\to\infty$ with the blocks **fixed**. The copying loss goes to zero. This proves (5) with no assumption that the full array itself has a nonsingular slice.

## 4 · A useful exact special case

If every vertical diagonal block is one-dimensional and its horizontal matrix is invertible of size $q$, then $e(T)=2\log q$ by (5) and the upper bound. In particular (2) forces maximal price at the square when $d=q$. The argument allows a different invertible horizontal matrix on each diagonal block.

[pre]: https://hexagonmath.org/pdf/2612.04265v2#page=9
[eto]: https://hexagonmath.org/pdf/2612.04265v2#page=35
[copy]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=24
