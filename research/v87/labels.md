# V87 · An exact answer for records along a line

LABELS-087. This is the most direct test of the original question. It treats the objects called **centered label tensors** in [OpenAI's Dedekind zeta manuscript, Definition 4.1][erh], restricted to collinear sites, and allows weights. It has a short independent proof and does not depend on the longer minimization argument.

## 1 · What is being measured?

At the origin keep the complete label $i$ in a finite nonempty set $I$. At each of finitely many other points $x$ on a line keep a function $f_x(i)$. Several observations at one point count as one tuple. Give each label a nonzero coefficient $c_i$. The array is

$$
T=\sum_{i\in I}c_i e_i\otimes\bigotimes_x e_{f_x(i)} .
$$

For each gap $e$ between consecutive sites including the origin, call its length $\ell_e$. Let $Y_e(i)$ be the **entire tuple of observations on the side of that gap away from the origin**. It need not distinguish all labels.

For a probability distribution $\mu$ on the labels write $h_\mu(Y)$ for ordinary Shannon entropy in natural units, and set $E(\mu)=\sum_e\ell_e h_\mu(Y_e)$. Use the local and geometric rules of [Simultaneous adelic comparison, Definition 1.2][sa]. At a finite place use the functional over $\overline{\mathbb Q}$ with normalized absolute value and scale $\lambda>0$. We also describe descent to the number field of the data. At a geometric value take all nonzero coefficients to have absolute value one. Then the proposed formula is

$$
\boxed{\displaystyle
P_\lambda(T)=\max_{\mu}
  \left(E(\mu)+\lambda\sum_i\mu_i\log|c_i|_v\right),
\qquad H(T)=\max_\mu E(\mu).}
\tag{1}
$$

There is **one** $\mu$ in each maximization, shared across every gap. The formula at a geometric value works also over a residue field. If only the origin is present, the result is the maximum coefficient price.

Three immediate predictions follow.

1. With all coefficients one, keeping the labels fixed while reducing the **coefficients** costs nothing at any prime on a line. Merging labels with coinciding residues is a separate operation. For example $0$ and $q$ are distinct exact labels even in a tensor over $\mathbb F_q$.
2. With integer coefficients, the first-order loss is
   $$
   D_p(T)=(\log p)\min_{\mu\in\mathcal M}\sum_i\mu_i\nu_p(c_i),
   \qquad \mathcal M=\operatorname*{argmax}_\mu E(\mu).
   \tag{2}
   $$
   Indeed an entropy maximizer gives one bound. Limits of maximizers of the perturbed objective as the scale decreases to zero are entropy maximizers by compactness, giving the other.
3. At any positive scales $\lambda_p$, summing the normalized losses and using any **one** $\mu\in\mathcal M$ gives
   $$
   \sum_p\frac{H-P_{p,\lambda_p}}{\lambda_p}
      \le \sum_p D_p
      \le\min_{\mu\in\mathcal M}\sum_i\mu_i\log|c_i|
      \le \log\max_i |c_i|.
   \tag{3}
   $$
   The middle step is just the integer product formula. Even for these simple tensors it can be strict.

This isolates one limit of an explanation in terms of hidden labels alone. The centered arrays in the Dedekind manuscript are only part of the proof. Its local estimates also use arithmetic tensors built from signals, and its placements use the plane. Formula (1) does not say that the prime-counting argument has zero loss.

## 2 · Proof by equal-frequency words

Take $n$ copies and group by the counts $n_i$ of the complete labels. Fix one such group, of type $\mu_i=n_i/n$. Its $M=n!/\prod_i n_i!$ words have the common coefficient $c=\prod_i c_i^{n_i}$. For a gap $e$ there are exactly
$$
N_e=\frac{n!}{\prod_y(\sum_{i:Y_e(i)=y}n_i)!}
$$
different strings of far-side records. Each occurs $M/N_e$ times since coordinate permutations act transitively on each type.

**Upper bound for a type.** A unit wire of dimension $N_e$ on every gap suffices. Each wire carries the whole record string on its outer side. At interior positions check that the longer tuple restricts to the shorter one, and output the local component. At the origin accept exactly the words compatible with the adjacent records. Every retained word has exactly one route. The maps have entries zero or one. Multiplying by $c$ gives the upper bound $\sum_e\ell_e\log N_e+\lambda\log |c|_v$.

**Matching lower bound for a type.** Supply auxiliary unit wires of dimensions $M/N_e$. At the origin assign the words in each fiber of a nearest record bijectively to the slots of that wire. Do this separately for the two sides. Projecting the complete label to its chosen pair of slots is an integral map. If the origin is itself an endpoint, keep the full word index there.

On either side work from the origin outwards. For two successive gaps let their record counts be $N$ and $N'$ with $N\ge N'$. Each string at the outer gap has exactly $N/N'$ possible extensions by the observation at the intervening site, again by permutation symmetry. Set $k=N/N'$. Replace the incoming slot by itself together with a vector of length $k$ depending only on the local observation string. Choose these vectors so **any** $k$ distinct strings give an invertible matrix with integral inverse. Use Vandermonde vectors at distinct residues over an algebraic closure, or distinct field elements for the geometric value. This does not require the intervening site to know any of the other observations.

Conditioned on an outer record, the words giving that record now have linearly independent slot vectors forming a basis with integral inverse. Indeed for each extension the incoming vectors were a basis and the $k$ different extensions give a basis of the extra factor. The dimension is $(M/N)k=M/N'$. This proves the assertion inductively from the nearest wire to the endpoint, where the endpoint record itself is retained. The result at each endpoint is a basis indexed by all $M$ words. When both sides are present the same word indexes the two bases. After the invertible endpoint changes the output is a diagonal of size $M$ with coefficient $c$.

Over a finite ground field for the geometric value one may choose the Vandermonde vectors in a common finite extension of degree $d$. To perform the construction over the original field, carry an additional slot of dimension $d$ on every gap and replace multiplication by an extension scalar by its $d$ by $d$ matrix. At the origin pass this extra slot straight through, or retain it on the outer side when the origin is an endpoint. Along the left half use transposed matrices in the left-to-right matrix product convention. Explicitly if the endpoint columns are $A,B$ over the extension and $\rho$ applies the regular representation to each block, the two factors surrounding the scalar diagonal are $\rho(A^{\mathsf t})^{\mathsf t}$ and $\rho(B^{\mathsf t})$ up to the choice of endpoint column convention. Each is invertible of size $dM$ over the original field. To see the orientation, a left slot passes from the center to the endpoint by transposed multiplication, so its $(a,i)$ block is $\rho(A_{ai})^{\mathsf t}$. The $(i,b)$ right block is $\rho(B_{bi})$. The extra cost $L\log d$ cancels, where $L=\sum_e\ell_e$.

The same procedure works over a number field with discrete valuation ring $O$ at the given place. Carry a basis for the finite free algebra $O[X]/(h)$ with $h$ monic lifting an irreducible degree-$d$ residue polynomial. Pick residues in this larger field and lift them. A multiplication matrix invertible modulo the maximal ideal has unit determinant and an integral inverse, as do the expanded endpoint changes.

Subtracting the auxiliary cost $\sum_e\ell_e\log(M/N_e)$ from $L\log M+\lambda\log |c|_v$ proves the lower bound. Thus the price of this type is exact even at finite $n$.

**Remove the type restriction.** The origin can select a type, so the maximum type price bounds $nP_\lambda(T)$ below. Conversely form the direct sum over all types and fold the coordinate blocks at each site. This costs at most $L|I|\log(n+1)$ above the maximum, by the direct sum rule and the number of types. Divide by $n$ and use the multinomial estimate $\log N_e=n h_\mu(Y_e)+O(\log(n+1))$ for each fixed alphabet. Rational types approximate all distributions. This proves (1).

**Reading (1) in both geometries.** On a uniform sample of $N$ labels, each $h_\mu(Y_e)$ is exactly the squared length of the AAC information point for that same string of records. Its local Rees image has the same length at **every** finite prime. For $N$ a power of the alphabet prime, the OpenAI reading at time one has the same squared displacement from time zero. These statements concern the report, including unbalanced outputs. The coefficient term still depends separately on the chosen finite place. [A quantitative version](sampling.md) gives a finite bound on the loss from using a single such sample for all gaps.

## 3 · Two tests with competing optima

**One distribution across gaps.** Give the left endpoint labels $a,b,c$ and the right endpoint labels $1,2,3$ with unit distances to the origin. Allow only the four pairs $(a,1),(b,1),(c,2),(c,3)$. The individual maximum entropies add to $\log9$. Uniform marginals cannot coexist because the first two left labels force the first right label. If $s$ is the combined mass of the first two pairs, the sum is at most $2h(s,1-s)+\log 2$, with equality for equal weights within each pair of alternatives. It is maximized at $s=1/2$. Thus the actual value is $\log8$.

**Different optima across primes.** Use all four pairs from two binary endpoints and keep the pair at the origin. Here $\mathcal M$ is the set of laws with uniform marginals. Compare coefficients
$$
\begin{pmatrix}2&3\\3&2\end{pmatrix}
\quad\text{and}\quad
\begin{pmatrix}2&2\\3&3\end{pmatrix}.
$$
For the first array put all mass on the off-diagonal at $2$ and all mass on the diagonal at $3$. Each marginal is uniform and both losses vanish, at every scale. The best **single** law pays $\log2$. For the second array every uniform-marginal law pays $(\log2+\log3)/2$ in total, so the sum of first-order losses is $\log\sqrt6$. Neither the list of coefficients nor the observation graph changed. Only their association changed.

More generally a common minimizing distribution in (3) exists exactly when the separate minimizing faces of $\mathcal M$ have nonempty intersection. All entropy maximizers have the same individual record marginals, by strict concavity on those marginals. Thus $\mathcal M$ is cut out of the probability simplex by linear constraints, and the extra question is an ordinary simultaneous feasibility problem. These comparisons do not supply an arithmetic family with growing multiplicity.

[erh]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf
[sa]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf
