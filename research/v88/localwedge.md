# V88 · Scored exterior sectors at a nontrivial finite place

[Notation](calculus.md) · [Insertion lemma](pricedbasis.md) · [Other pressure](localpowers.md)

Use the signed tensor of [OpenAI ATG Appendix B][atg]. Each input $i$ chooses a subset $S_i\subseteq [n]$. The coefficient is the determinant of all columns $v_i\otimes e_j$ with $j\in S_i$, in lexicographic input and color order. Use the fixed product basis for the output and declare the entry zero unless there are $rn$ columns. A change of order contributes only a sign. A general change of determinant normalization would contribute a scalar cost, so is not implicit here. Sector $T_n(k)$ fixes each $|S_i|=k_i$. Write
$$
 M_n=\max_{k:T_n(k)\ne0}\{P(T_n(k);x)+t\cdot k\},\qquad \Delta=W(\{x_i\}),
$$
where $W$ is half perimeter. For $s$ input vectors and $Z_{\rm L}$ the isotropic probability law with logistic unit projections, we claim
$$
 0\le n\mathbb E f(Z_{\rm L})-M_n\le s\Delta\log(n+1).
 \tag{1}
$$
This includes zero width. The rank zero case uses the empty determinant.

## 1 · The limit and local operations

Grouping by color shows that possible $k$ are sums of $n$ incidence vectors of bases. Every surviving entry is a signed product of $n$ determinants. Thus the scalar value after coalescing points is bounded above linearly in $n$. Moving the legs back costs at most $\sum_i n\log(2)\|x_i-x_1\|$. Splitting into fixed blocks with prescribed degrees in each gives a product up to a sign depending only on those degrees. Indeed when ordering columns by block first, each interchange count is a product of block counts. Independent of the actual subsets, it gives a unit. Projection gives superadditivity. Hence $\Phi=\lim M_n/n=\sup_n M_n/n$ exists and is finite.

Conversely split $jn$ colors into $j$ blocks of size $n$. Each sector is a sum of at most $(n+1)^{sj}$ products on these blocks with matched totals and hence unchanged score. The sum bound and division by $j$ give (1) with $\Phi$ in place of the expectation. All maps here are integral.

The function $\Phi$ is convex in placements and scores by convexity on every sector, and invariant under translation in space. A simultaneous intercept shift by $b$ adds $rb$. At a common pair one may add an integral combination of available vectors. As in ATG Lemma B.3, make the inputs consecutive, substitute on generators in the direct sum of the color spaces, wedge and transpose the resulting integral matrix in the subset bases. Resolving by old degrees uses polynomially many terms with unchanged score. Scaling $v_i$ by $\gamma$ multiplies a sector by $\gamma^{k_i}$, exactly compensated by adding $\alpha(\gamma)$ to the intercept. These facts give steps 1 and 2 of [the insertion lemma](pricedbasis.md).

For lists on independent subspaces, use ordered coordinates adapted to the sum. Then the pressure adds by determinant factorization with signs fixed by degrees. Passing back to the original coordinates subtracts $\alpha(\det B)$ once per color for the chosen adapted basis $B$. In particular, a basis supplied at multiple pairs per vector has pressure
$$
 -\alpha(\det B)+\sum_{i\in B}\mathbb E\max_{C\text{ on }i} C(Z_{\rm L}).
 \tag{2}
$$
Indeed in one dimension use the standard vector, so all surviving coefficients are units $\pm1$ before and after reduction. The two homogeneous geometries of [the slope argument §2](primegap.md) bound every sector. Their optimized limits agree by ATG Theorem B.1 in the two fields, giving the scalar formula. Nothing about reduction of the original list has been assumed.

## 2 · Diminishing increments and a common segment

For labelled lists $A,B$ with common spanning sublist,
$$
 \Phi(A\cup B)+\Phi(A\cap B)\le \Phi(A)+\Phi(B).
 \tag{3}
$$
The shear in ATG Lemma B.3 has determinant one. In $V\oplus V$ send $(a,b)\mapsto(a+b,b)$ and at shared pairs restore $(0,v)$ from $(v,v),(v,0)$ by subtraction, reversible by addition. For the target on the left the second copy is filled by the shared $(0,v)$ columns. Therefore the exclusive second-list columns $(v,v)$ can be used as $(v,0)$ on those sectors, since any term using one extra second component vanishes. All comparisons retain the chosen frame.

For a pair $D$, add a copy of every vector at $C_i+tD$, retaining the original. Call the pressure $F(t)$ for $t\ge0$. This is convex and $F(0)=\Phi$. At integer $n$ the intermediate layers $C_i+jD$ for $0\le j\le n$ are free by convexity of the available hull. By (3) and translation, $F(n+1)-F(n)\le F(1)-F(0)$. Put $d=r\mathbb E D(Z_{\rm L})_+$. For constants $c,U$ independent of $n$ we have
$$
 c+nd\le F(n)\le U+nd .
$$
For the lower bound keep one basis with both layers and apply (2). For the upper bound rescale every input once to be integral, shifting its scores in both layers. The large-scale geometry bounds the price on integral sectors from above since the scalar value at the collapsed placement is nonpositive. Apply ordinary ATG B.1 to this fixed rescaled list with its two layers. At any momentum the preferred translate adds $nD_+$ to every chosen element of a basis, giving the stated slope exactly.

Convexity bounds the first increment from above by the limiting average. Inequality (3) bounds it from below by the same average. Thus it is $d$, also the increase in the right hand side of (1) per color. [V88.Valued.extrusion](lean/V88/Extrusion.lean) checks this implication without assuming homogeneity of $P$. It iterates over any finite set of segments.

## 3 · One insertion and the two endpoints

Use the construction of [the pivot lemma](pricedbasis.md) with $u$ at $A$. After equal extrusions include the free copies of $u$ on $Z+g$. Choose $r-1$ elements of the old list which complete $u$ to a basis. Apply (3) with the full enlarged old list and a smaller list consisting of these complementary elements, the free copies and the new copies of $u$ on $Z+A$. Their intersection spans. By (2) the complementary terms and the determinant normalization cancel. Thus the increase of $\Phi$ is at most
$$
 \mathbb E\{\max(Z+g,Z+A)-(Z+g)\}(Z_{\rm L})
   =\mathbb E (A-g)_+(Z_{\rm L}).
$$
This equals the increase of the proposed answer. The argument for generic intercepts extends to ties since $\Phi$ is Lipschitz in the scores with constant $r$ in sup norm, by the total degree.

Begin with any basis $B$ of the target list and insert the other elements successively. Then for each inserted $u=\sum_{i\in B}d_i v_i$ at $A$, insert copies of each used $v_i$ at $A-\alpha(d_i)$. At the end these copies supply the original $u$ by the scalar and sum rules. They also render it redundant in (1), by the determinant expansion in the pivot lemma. All original insertions can therefore be erased at this endpoint. The remaining system has value (2) on both sides. The proposed answer minus the actual pressure is nondecreasing from zero to zero. This proves equality at every intermediate list, including the target, and establishes (1).

[atg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=97
