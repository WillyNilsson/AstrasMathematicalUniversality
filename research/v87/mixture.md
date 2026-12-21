# V87 · Information bounds for a tensor with an index at one site

MIXTURE-087 and LOCAL-087. Proof draft for independent review. This argument uses no line ordering, simultaneous basis choice, matrix blow-up or determinant conjecture. The [Lean results on finite menus and Shannon readings](sampling.md) supply parts of the comparison. The limiting argument, the tensor applications and the coding bounds below are hand proofs.

**Idea.** Separate the price of an individual tensor from the extra price of keeping several possibilities available together. If we first tell someone which group the possibilities came from, how much of that extra price goes away? The answer is a difference of concave function values. Ordinary mutual information bounds this difference from **both** sides. Sites that can learn from the choice give a geometric lower bound. Joint information gives an upper bound.

## 1 · Setup and statement

Fix a finite set $S$ of sites in the plane with a distinguished site $o$. Let $W(A)$ be the normalized mean width of $A$, equal to half the perimeter of its convex hull. Put $W=W(S)$. Take a geometric or finite-place tensor functional $P$ with the product, restriction and direct sum rules of [Simultaneous adelic comparison, Definition 1.2][sa]. The arguments use natural units. We need the following consequences.

* Local integral maps are allowed. Coordinate permutations, inserting fixed basis vectors and grouping legs at one site are free. In the geometric case all local maps are allowed.
* On a direct sum over all sites in $S$, the price at $W>0$ is $W\log\sum_i\exp(P_i/W)$. Hence the price of any sum of $L$ nonzero tensors on these sites is at most the largest summand price plus $W\log L$, by folding blocks locally. At width zero use the maximum.
* For the lower bound in §§4–5 we also use the **ordinary tap bound** of [the same paper, Proposition 3.5, pp. 25–26][tap]. If a symbol from $L$ possibilities is readable at each site of $A\ne\emptyset$, copying it to the remaining sites raises the price by at most $(W-W(A))\log L$. We use it only on exact classical basis indices. For geometric functionals see also [the Dedekind zeta paper, Lemma 6.1][reveal].

Choose a finite nonempty alphabet $I$ and nonzero tensors $T_i$ of the same format, with arbitrary entries. Give the distinguished site a separate basis index. For nonzero coefficients $a_i$ form
$$
T(a)=\sum_{i\in I}a_i e_i\otimes T_i,\qquad c_i=P(a_i).
$$
A tensor with a chosen basis on a leg can be written this way by taking its nonzero slices as the $T_i$. Specify this presentation. An arbitrary change of basis before slicing can change what information is distinguishable. At any site $j$ let $Y_j(i)$ be a deterministic report which is locally readable on $T_i$ with its tag. Concretely, the nonzero basis terms at $j$ for different report values must use disjoint sets of indices. Constant reports are allowed, and $Y_o(i)=i$. For a centered label tensor each other $T_i$ factor is just the basis vector for its report.

There is a continuous concave function $\Phi$ on the probability simplex, depending on $P$ and these slices, with
$$
P(T(a))=\max_\mu\{\Phi(\mu)+\langle c,\mu\rangle\},
\qquad \Phi(\delta_i)=P(T_i).
\tag{1}
$$
Consider a finite hidden variable $Z$ with probabilities $\rho_z$ and conditional label laws $\nu_z$, giving $X\sim\mu=\sum_z\rho_z\nu_z$. Define
$$
J_\Phi(Z;X)=\Phi(\mu)-\sum_z\rho_z\Phi(\nu_z).
$$
With $I_j=I(Z;Y_j(X))$, the claim is
$$
\boxed{\displaystyle
\int_0^{I(Z;X)} W(\{o\}\cup\{j:I_j\ge t\})\,dt
\ \le\ J_\Phi(Z;X)\ \le\ W I(Z;X).}
\tag{2}
$$
The integral is a finite sum. For example, with just two outer sites having $I_1\ge I_2$, the lower bound is $W I_2+\|v_1-o\|(I_1-I_2)$. The proof uses the entropy of an individual observation at each site. Pooling two observations changes the decoding problem.

Subtracting $\sum_i\mu_i P(T_i)$ from $\Phi$ leaves both gaps unchanged. In particular both this normalized function and its complement in $W H(\mu)$ are concave. Equality in the upper bound holds if every extreme site determines as much about $Z$ as $X$ does. The lower bound can vanish even when the full label determines $Z$. With two independent bits on opposite ends of a line, the center retaining both and $Z$ their parity, the price function is the sum of the two marginal entropies times their distances from the center. Conditioning on parity preserves both marginals. See [the line calculation](labels.md).

## 2 · Types, coverings and continuity

Write $D_n(\mu)$ for all words of length $n$ and empirical law $\mu$, when $n\mu$ is integral. For $D\subset I^n$ nonempty write $p(D)$ for the price of $T(1)^{\otimes n}$ restricted to words in $D$ by a coordinate projection at $o$. We suppress the word length. Cartesian products of sets give sums of prices, coordinate permutations preserve price, and inclusion increases it weakly. For a singleton $\{x\}$ we have $p(\{x\})=\sum_i n\mu_i P(T_i)$.

**Covering observation.** Suppose a finite group of price-preserving permutations is transitive on $D$, and $B\subset D$ is nonempty. Then
$$
0\le p(D)-p(B)\le
 W\left(\log\frac{|D|}{|B|}+\log(2+\log |D|)\right).
\tag{3}
$$
A random translate of $B$ contains each word with probability $|B|/|D|$. Taking $\lceil (1+\log |D|)|D|/|B|\rceil$ independent translates leaves an expected number less than one uncovered. Trim the cover to a partition by keeping each word only in its first translate. Trimming is a coordinate projection at $o$. Apply the sum bound, so no division by a covering multiplicity or cancellation in the coefficient field is required.

Define for rational $\mu$
$$
\Phi(\mu)=\lim_{n\to\infty,\ n\mu\ \mathrm{integral}}\frac{p(D_n(\mu))}{n}.
$$
The limit exists by superadditivity on multiples of a common denominator and the linear upper bound from summing singletons. More precisely
$$
0\le \Phi(\mu)-p(D_n(\mu))/n
\le W\left(H(\mu)-\tfrac1n\log |D_n(\mu)|\right).
\tag{4}
$$
Use (3) on the length-$kn$ class with subset $D_n(\mu)^k$. Divide by $kn$ and let $k$ increase. We use $\log |D_n(\mu)|=nH(\mu)+O_{|I|}(\log(n+1))$ from multinomial counts. The lower inequality is superadditivity.

For a rational mixture put into $D_n(\mu)$ a product of classes of lengths $n\rho_z$ and laws $\nu_z$, ignoring zero weights. Membership gives the lower inequality $J_\Phi\ge0$. Applying (3) to this subset and passing to the limit gives $J_\Phi\le W[H(\mu)-\sum_z\rho_z H(\nu_z)]$. This is the upper side of (2). In these and subsequent rational limits take multiples of all denominators.

For completeness let $L(\mu)=\Phi(\mu)-\sum_i\mu_iP(T_i)$. The singleton estimates give $0\le L\le W\log |I|$. If two rational laws have total variation $d\in(0,1)$, write each as the common part of mass $1-d$ and a residual of mass $d$. Apply the mixture bounds to both. The common contribution cancels, giving
$$
|L(\mu)-L(\mu')|\le W\big(h(d)+d\log |I|\big)
$$
where $h$ is binary entropy in natural units. At $d=0,1$ use the trivial bounds. This gives a unique continuous extension, with both mixture inequalities for real laws by approximation of the full joint table. Conditioning at a zero mass causes no difficulty because the functions are bounded.

Finally, on a type the coefficient contribution is exactly $n\langle c,\mu\rangle$. Projection onto any fixed rational type in large powers gives one direction of (1). For the other, decompose a power into at most $(n+1)^{|I|}$ types, use (4) and the sum bound, then divide by $n$ and take a limit. The penalty tends to zero. This argument needs neither a density assumption on the allowed coefficients nor closure of any orbit.

## 3 · Why independent blocks add

We will apply the same construction to a block of $m$ indexed tensors on the same sites. An input symbol is now a tuple, its slice the tensor product of its $m$ slices, and each site can read its tuple of reports. Denote the price function for this presentation by $\Phi_m$. For independent laws,
$$
\Phi_m(\mu_1\otimes\cdots\otimes\mu_m)=\sum_{r=1}^m\Phi_r^{\mathrm{single}}(\mu_r).
\tag{5}
$$
The right hand functions are those of the respective single presentations. For rational laws a joint type with the product proportions lies inside the Cartesian product of the column types. The larger set has a transitive price-preserving action by **independent** permutations of positions within columns, applied at every site. Its price is the sum. The two sets have the same exponential growth rate since product entropies add. Apply (3) to bound the reverse price difference by $O(\log n)$ for fixed $m$, divide by $n$ and then use continuity. We take this limit separately for each fixed block size. No estimate uniform in $m$ is used.

## 4 · A choice decodable at several sites

Fix $o\in A\subset S$. First prove
$$
J_\Phi(Z;X)\ge W(A)\min_{j\in A} I_j.
\tag{6}
$$
Assume rational data and $0<R<\min_{j\in A} I_j$. For $K=\lfloor e^{nR}\rfloor$, draw $K$ words $z$ independently and uniformly from the type class of the hidden choice. For each such word take the set $B_z$ of input words $x$ having the prescribed joint type with $z$. This is the product of conditional classes used in §2 up to permutation, so $p(B_z)/n\to\sum_b\rho_b\Phi(\nu_b)$ uniformly in the chosen words.

For a word $x\in B_z$, a site $j$ recognizes the candidate $z$ if its observed word and $z$ have the prescribed joint type. The intended word passes. For another independent candidate the chance to pass is
$$
\frac{\prod_y \binom{n p_j(y)}{(n p_{Zj}(b,y))_b}}
     {\binom{n}{(n\rho_b)_b}}
=\exp[-n I_j+O(\log(n+1))],
$$
where $p_{Zj}$ is the joint law of $Z,Y_j$ and $p_j$ its $Y_j$ marginal. The estimate holds for every fixed $x$. The numerator uses multinomials inside each observed value.

Delete from each $B_z$ the words with a competing candidate at any site of $A$. By the union bound the expected mean deleted fraction is at most $|A|K\exp[-n\min_{j\in A} I_j+O(\log(n+1))]$, which tends to zero. Thus one list has at least $K/2$ surviving candidates with at least half the words kept in each. Label these good sets $B'_z$. They are disjoint since $o\in A$. Within $B_z$ permutations inside each block of identical hidden symbols act transitively. By (3), $p(B'_z)\ge p(B_z)-O(\log(n+1))$. Counting words alone would not have justified the price claim without this step.

Restrict $D_n(\mu)$ at the center to the union of the good sets. Each site of $A$ can read the surviving candidate locally and append a basis tag. Copy this tag to all sites using the ordinary tap bound. The resulting tensor is a direct sum, with each block of price $p(B'_z)$, since a fixed tag within a block can be inserted or erased locally. For $K'$ surviving candidates this gives
$$
p(D_n(\mu))\ge \min_z p(B'_z)+W\log K'-(W-W(A))\log K'.
$$
Divide by $n$, let $n$ grow, and let $R$ tend up to the minimum. The zero-rate case follows from concavity. Continuity proves (6) for arbitrary laws.

## 5 · Different sites learn different amounts

The maximum of (6) over $A$ can be strictly smaller than the integral in (2). We use the fact that differences of conditional averages telescope. If $U_0,\ldots,U_l$ are successively longer prefixes of a description of $Z$, then $J_\Phi(Z;X)$ is the sum of the mean conditional gaps for revealing each next prefix and the residual gap after the last prefix. The residual is nonnegative. This is just cancellation of intermediate averages, valid for every concave function.

Take $m$ independent copies of the joint experiment. By (5), both the unconditional and each conditional product law give
$$
J_{\Phi_m}(Z^m;X^m)=m J_\Phi(Z;X).
$$
Write $h=H(Z)$ and $h_j=H(Z\mid Y_j)$, so $I_j=h-h_j$. We may take $h>0$. Choose a finite partition $0=r_0<\cdots<r_l=h+\epsilon$. Give each possible hidden word an independent uniformly random binary string of length $\lfloor m r_l/\log 2\rfloor$. Let $U_k$ be its prefix of length $\lfloor m r_k/\log 2\rfloor$.

There are deterministic choices of the strings with
$$
H(Z^m\mid U_k,Y_j^m)=o(m)\quad\text{for all }r_k>h_j,\qquad
H(Z^m\mid U_l)=o(m).
\tag{7}
$$
Indeed, for a given observation word keep candidates of conditional probability at least $e^{-m(h_j+\eta)}$ with $0<\eta<r_k-h_j$. The correct word is on the list with probability tending to one by the law of large numbers for conditional log probabilities. The list has at most $e^{m(h_j+\eta)}$ words. A collision with the correct prefix therefore has probability tending to zero. Use a constant observation for the last assertion. There are finitely many requirements, so the sum of decoding error probabilities can be made $o(1)$ by one assignment. Recording an error flag and, on error, the full word proves (7).

Put $A_k=\{j:h_j<r_k\}$, adjoining $o$ if needed. If $r_k\le h_o$ all sites have $h_j\ge r_k$ and the weight is zero. Otherwise $o$ is already present. Write $a_k=H(U_{k+1}\mid U_k)$. In each conditional law given $U_k=u$, the minimum over $j\in A_k$ of the next mutual information is at least
$$
H(U_{k+1}\mid U_k=u)
-\sum_{j\in A_k} H(Z^m\mid U_k=u,Y_j^m).
$$
Apply (6) conditionally and **then** average. For a positive-width step the average cost of the subtracted terms is $o(m)$ by (7). Thus
$$
m J_\Phi(Z;X)\ge\sum_{k<l}W(A_k)a_k-o(m).
$$
Now $a_k\le m(r_{k+1}-r_k)+\log 2$ and $\sum_k a_k=H(U_l)=mh-o(m)$. The total shortfall from the interval capacities, with the rounding allowance included, is at most $m\epsilon+o(m)$. Replacing $a_k/m$ by the interval lengths in the last lower bound costs at most $W\epsilon+o(1)$. Send $m$ to infinity for a fixed partition, then refine and let $\epsilon$ decrease to zero. On $[0,h]$ the substitution $t=h-r$ gives exactly (2). Strict or weak comparisons at the finitely many jumps have the same integral.

The two uses of many copies have different purposes. In §4 a list separates possible hidden words **at all selected sites**. Here nested prefixes make the information received by the different sites nearly maximal on different intervals. No assumption of independence between the reports within one experiment is used.

## 6 · Consequences and limits

**A common invariant for the comparison.** Every mutual information in (2) is a difference of three Shannon entropies. On uniformly presented joint experiments, (6) of [sampling.md](sampling.md) reads them as differences of actual copy prices or arithmetic measurements. The coefficient $W(A)$ is itself the price of a shared bit on $A$ divided by $\log 2$. Thus the upper and lower bounds for an arbitrary indexed tensor use quantities for which we have a comparison between the two systems. The local reading prime can be held fixed. This does not compute every $\Phi$ or identify the ambient tensor functionals.

**Exact on nested records in the plane.** For a centered basis tensor suppose the reports at the outer sites form a chain $F_1,\ldots,F_d$, ordered from coarsest to finest. Add $F_0$ constant and write $S_i=\{o\}\cup\{\text{sites of }F_i,\ldots,F_d\}$. With ties choose any compatible ordering. Then
$$
\Phi(\mu)=\sum_{i=1}^d W(S_i) H_\mu(F_i\mid F_{i-1}).
\tag{8}
$$
To see this reveal $F_i$ after $F_{i-1}$. In each conditional law all earlier sites are fixed basis vectors, so they can be erased without changing any type price. Every remaining site decodes $F_i$. Both sides of (2) now give exactly $W(S_i)$ times the conditional entropy in that law. After all reports are given, only the tag at $o$ varies. Its type vector is equivalent by integral maps to a fixed basis vector, of price zero. Telescoping proves (8). Zero probabilities are harmless. Taking the gap for a general hidden choice and summing by parts gives equality in the lower side of (2), since the individual mutual informations are nondecreasing along the chain. For two nested reports with different positive mutual informations and different widths this can strictly improve the best single use of (6). Equation (1) now accommodates arbitrary nonzero coefficients for these noncollinear examples.

**An exact dual, and what is sampled.** Let $\mathcal D$ be a compact set of allowed laws containing all point masses, for example laws on at most $b$ labels or all $N$-slot empirical laws. Put $V(c)=\max_\mu(\Phi(\mu)+\langle c,\mu\rangle)$ and $V_\mathcal D(c)$ for the maximum restricted to $\mathcal D$. Then
$$
\boxed{\displaystyle
\sup_{c\in\mathbb R^I}(V(c)-V_\mathcal D(c))
=\sup_\mu\ \min_{\substack{\sum_z\rho_z\nu_z=\mu\\\nu_z\in\mathcal D}}
 J_\Phi(Z;X).}
\tag{9}
$$
The graph over $\mathcal D$ has compact convex hull in finite dimension. Its top height over $\mu$ is the maximum of $\sum\rho_z\Phi(\nu_z)$ among mixtures producing $\mu$. It is attained with at most $|I|+1$ constituents by the convex hull theorem of Carathéodory in the affine space of laws and one height. Apply the separating-plane argument of [sampling.md, (5)](sampling.md) and interchange the suprema. All real rewards are allowed here. At a fixed place with discretely spaced coefficient prices the right side is still an upper bound for the supremum over available coefficients.

For laws supported on at most $b$ labels, $V_\mathcal D(c)$ at actual coefficient prices is exactly the **best genuine deletion price** by (1) on each retained subset. For $N$ slots, the law can have repeats and the optimized quantity is $\Phi$ at an empirical distribution, **a limiting type price**. These two finite experiments differ. In the latter, mixing the empirical laws from independent draws of $\mu$ gives
$$
0\le V(c)-V_\mathcal D(c)\le W\log(1+(|I|-1)/N)
$$
by the upper side of (2) and the elementary entropy estimate of [sampling.md, §3](sampling.md). Inequality (4) gives a separate bound for representing each type with only one word length. For actual power tensors the sum bound alone gives the uniform finite error $W|I|\log(N+1)/N$ when keeping only the best type in the $N$th power and dividing its price by $N$.

**Symmetric deletion at fixed reward.** Suppose a finite group acts transitively on the labels, preserves $\Phi$ under relabeling and preserves $\mathcal D$. For example, translations of the [centered group examples](polygon.md) act by local permutations. At zero reward the maximum in (1) occurs at the uniform law $u$ by averaging. Average translates of a maximizing allowed law to realize $u$. Thus the actual loss equals the minimum $J_\Phi$ at $u$ in (9), even without varying rewards. The [two-label calculation](polygon.md) evaluates that loss with ordinary mutual information.

**Review boundary.** This proof uses standard methods of types, random coding, random binning, the published tap bound and finite-dimensional convexity. For the use of empirical restrictions in the source see also [Proposition 3.17 and its proof][types]. The argument does not prove that the lower side of (2) is always an equality, that every spectral function is determined by these bounds, or that a choice of basis at the center is canonical. The proof of the two-sided estimate deserves independent review, especially (3), the transitive actions used in (5), and conditioning before averaging in §5.

[sa]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf#page=2
[tap]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf#page=25
[types]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf#page=30
[reveal]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=38
