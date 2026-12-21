# V88 · Which coefficients can still change a measurement?

**Status.** The comparison in §§1–3 is proved in [Scalar](lean/V88/Scalar.lean), [Visible](lean/V88/Visible.lean) and [Labels](lean/V88/Labels.lean), directly for the AAC definitions. The formula in §4 and the controls in §5 are hand arguments.

## 1 · A general comparison

Use any finite nonempty list of slots $V$ placed at $y_v$ in a set of sites. Repetitions are permitted. A sample $s\in\Omega$ gives a local index $[s]_v$ at each slot, determined by a partition. Write
$$
T(\mu)=\sum_{s\in\Omega}\mu_s\bigotimes_v e_{[s]_v}.
$$
The sample set is finite and may be empty. Let $A$ be a commutative ring with maps $a:A\to K$, $b:A\to L$ to two AAC valued seminormed rings. Let $F,G$ be functionals over $K,L$ with
$$
F(aT)\le G(bT)
$$
for all tensor classes over $A$ on those sites. Neither coefficient map is required to be injective. For a finite list of factors $j$, let $f_j(s)\in K$ and $g_j(s)\in L$ each be readable from the same slot $v(j)$. A slot can serve many factors. Put $f=\prod_j f_j$, $g=\prod_j g_j$ and suppose
$$
|f(s)|_K\le |g(s)|_L\qquad\text{for every }s.
$$
This compares products. The inequalities can go the other way on some individual factors. Then [`visible_le`](lean/V88/Visible.lean) gives
$$
F(T(f\cdot a\mu))\le G(T(g\cdot b\mu))
\tag{1}
$$
for every $\mu:\Omega\to A$. Under equality in both hypotheses the conclusion is equality by exchanging the two sides. There are no assumptions about a Euclidean plane, characteristic, completeness or inverses.

## 2 · Proof

First [`scalar_eq`](lean/V88/Scalar.lean) gives the exact scalar value. For a scalar $c$ of positive absolute value, in each tensor power apply the same box to $1$ and to $c^{k}$. The second output is $c^k$ times the first, so a form comparison cancels after including $k\log|c|$ in the second log budget. Thus the scalar-one bound is implied by the scalar-$c$ bound. By the multiplicative version of AAC monotonicity we get $1\le F(c)/|c|$. The reverse inequality, including the case $|c|=0$, is the ordinary AAC scalar bound.

For each word $s=(s_i)_{i=1}^n$ record
$$
\tau(s)=\left(\prod_i f_j(s_i),\ \prod_i g_j(s_i)\right)_j .
$$
Each component of $\tau$ can be read from its own slot. There are at most $(n+1)^{|\Omega|}$ records since permuting a word does not change it. For one record $r$, let $B_r$ be the constant array over $A$ formed by retaining these words in $T(\mu)^{\otimes n}$. The corresponding pieces on the two sides are $c_r aB_r$ and $d_r bB_r$, with $c_r,d_r$ given by multiplying the two respective lists of record entries. The scalar hypothesis gives $|c_r|\le|d_r|$. Hence
$$
F(c_r aB_r)\le G(d_r bB_r)\le G(T(g\cdot b\mu))^n .
$$
The last inequality is the key. Simultaneous selection of a record is a product of local coordinate projections, since the slots only need to check their own components. It remains valid when different samples yield the same tuple of indices.

Sum all records on the left. The AAC sum bound costs at most $(n+1)^{w|\Omega|}$ as a factor, with $w$ the left binary diagonal rate. Taking roots gives (1). The argument does not divide by a count in the coefficient ring.

## 3 · The original six pairs

[`read_eq`](lean/V88/Labels.lean) passes to AAC layouts by including the reading site in each finite test before taking the supremum. If one site knows the complete sample, **arbitrary** pairs of coefficient families of equal absolute values satisfy the readability condition. For two lifts of one constant-ring price as in [finite.md](finite.md), the resulting values therefore agree. No interpolation or choice of greatest lift is necessary here.

In particular [`V88.Value.six`](lean/V88/Labels.lean) uses the actual local functionals and `Relay.originalAAC`, with $s$ running over `V87.Coupled.Slots`, the six ordered pairs. The origin knows the whole sample and the observers keep their coordinates. For
$$
T(c)=\sum_{i\ne j} c_{ij} e_{ij}^{\,0}\otimes e_i^x\otimes e_j^y
$$
all lifts of a prescribed constant-ring price give the same answer for all $c$ with the same six absolute values. This includes zero coefficients. It also applies to every finite pair of reports, with no balance hypothesis. In the case $c=1$ the tensor is already constant. The theorem does not force two **different starting prices** to agree on it.

## 4 · A finite formula when the complete label is visible

Let $d$ denote the number of nonzero labels and $t_i=\log|c_i|$, assuming faithful absolute value and deleting zero labels. For each count vector $h$ of length $d$ with $|h|=n$ let $p_n(h)$ be the log price, **on constants**, of the $n$-fold tensor restricted at the center to words with these counts, all weights one. Let $w$ be the binary diagonal rate on the tested sites. The proof of §2 gives, for $d\ge1$,
$$
0\le \log G(T(c))-
\frac1n\max_{|h|=n}\big(p_n(h)+h\cdot t\big)
\le \frac{w}{n}\log\binom{n+d-1}{d-1}.
$$
Each separate lower bound uses the center's projection onto a count vector in the full power. If the center is the only site, its index still separates the samples and $w=0$. Thus the function of log absolute values on a nonempty fixed support is convex, coordinatewise nondecreasing and $1$-Lipschitz in the maximum norm, by the finite formulas. This is the type mechanism of [V87 mixture §§1–2](../v87/mixture.md) with the choices of coefficient ring and lift now explicit. For the six pairs one needs just $\binom{n+5}{5}$ count vectors. Calculating the $p_n(h)$ remains a substantive question.

## 5 · Two different issues

* **Entry sizes alone.** Over $\mathbb Q$ at $3$ the all-ones $2$-by-$2$ matrix and $\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$ have the same entry sizes. The first is a product of unit vectors in the valuation norm, with value one. The second has determinant $-2$, a unit at $3$, so integral row operations make it the identity and its value is $2^w$ for wire distance $w>0$. No slot reads the full pair of row and column indices in this example. The signs in the second matrix also do not factor into a row sign and a column sign. Thus arbitrary entrywise replacement based on sizes is false.
* **A fixed array in different lifts.** The matrices above are two different arrays. For a *fixed* matrix even arbitrary entries from the real-power ring cannot distinguish two lifts with the same wire price. In the fraction field, pick a nonzero entry of maximum absolute value, pivot on it and clear its row and column by integral elementary matrices with integral inverses. Continue on the complement. This reduces the matrix to a diagonal with the same price. The local matrix rule extends to fractions by scalar clearing using §2. The direct-sum rule of [rigidity §4](rigidity.md) gives value $(\sum_i |d_i|^{1/w})^w$ on the resulting diagonal for $w>0$, and the largest $|d_i|$ for coincident sites. The zero matrix has value zero. This argument uses the type proof of the direct-sum rule over a valued field. It says nothing about lifting an arbitrary three-site array without a full label.
