# V88 · One four-input tensor for the three terms of abc

**Status.** Hand theorems with [selected Lean proofs and tests](markchecks.md). These are reformulations and comparisons. They do not prove a new abc estimate or establish that the authors used the same proof.

## 1 · What is shared?

Let $a,b$ be coprime positive integers with $a+b=c$. A single array has three ways to group four inputs into two pairs. The groups will read $a,b,c$ respectively. This is possible because the three products of complementary two-by-two determinants of four vectors already obey the addition relation.

At each prime an ordinary matrix is priced by rank and a local one by the orders of its invariant factors. This matrix calculation is forced both in the [AAC ground tests](groundtests.md) after the [unlabelled identification](bidirectional.md) and for each individual finite-place price in [OpenAI's comparison](calculus.md). We give the matrix argument in [§1 of the proof](markproof.md). The universal formulas here require neither an expectation over local prices nor identification of global witnesses.

With the prime normalized so one factor of $p$ costs one unit, consider the difference between the two prices. A short spatial separation makes a single lost dimension expensive relative to the available space, however many powers of $p$ caused it. At large separation the number of powers matters. Both readings can be expressed using exactly the same integer arrays.

## 2 · Objects and limits

Use the four vectors in the indicated order
$$
 v_0=(1,0),\quad v_1=(0,1),\quad v_2=(1,1),\quad v_3=(b,c).
$$
Write $d_{ij}=\det(v_i,v_j)$. Then $d_{01}d_{23}=a$, $d_{02}d_{13}=-b$, $d_{03}d_{12}=-c$. Take the [signed exterior sector](localwedge.md) on $n=2m\ge2$ colors with degrees $(m,m,m,m)$. There are four legs of dimension $\binom{n}{m}$. For $J=1,2,3$ group $0,J$ at one point and the other two at a point at distance $d>0$. Write $X_{n,J}$ for this integer matrix and $M_J=a,b,c$ respectively. The index $J$ is retained even if two integers coincide.

Let $H_d(X)=d\log\operatorname{rank}_{\mathbb Q}X$, and let $P_{p,d}$ be the local value with $|p|_p=1/p$ and scalar rate $\lambda_p=1/\log p$. Thus the local scalar cost is $\operatorname{ord}_p$ and the coefficient $1/\lambda_p$ of each loss in the comparison is $\log p$. Define
$$
 B_{n,J}(d)=\frac{1}{2dn}\sum_p\log p\,
               [H_d(X_{n,J})-P_{p,d}(X_{n,J})].
$$
The sum is finite at each length. A prime outside $abc$ can contribute. Nevertheless for $M=M_J$,
$$
 \boxed{\lim_{n\to\infty,\ n\ {\rm even}}B_{n,J}(d)
 = B_M(d)=\sum_{p\mid M}\log p\,\log\!\frac{2}{1+\exp(-\operatorname{ord}_p(M)/(2d))}.}
 \tag{1}
$$
This first takes a limit at fixed $d$. It uses the [prescribed-sector theorem](sector.md) at the finitely many indicated primes and [a bound on the entire remaining sum](marktail.md). Taking a limit separately at each prime would leave a gap.

The endpoints are
$$
 \lim_{d\downarrow0}\frac{B_a(d)+B_b(d)+B_c(d)}{\log2}
    =\log\operatorname{rad}(abc),\qquad
 \lim_{d\to\infty}4dB_c(d)=\log c .
 \tag{2}
$$
Here the radical counts each prime once. The endpoint identities on the right of (1) and their equivalence to the usual abc inequality are [proved in Lean](lean/V88/MarkedEstimate.lean). The passage from actual matrices to (1) uses hand proofs.

## 3 · A finite alternative and a trap

For any **one** length and any cut, the gcd of all two-by-two minors is exactly $M_J$. Equivalently, rank after reduction is one exactly at primes dividing $M_J$, and the second Smith order at those primes is exactly its multiplicity. But **any** rank decrease is too weak a test. With $(a,b,c)=(1,2,3)$ at $n=2$, the first cut has absolute determinant 5 and rank three modulo 5. At $n=4$ the same cut has rank 21 modulo 5 and 36 in characteristic zero.

[The proof for every length](markrank.md) gives many independent vectors surviving at every other prime. [Uniform tail control](marktail.md) then yields a [finite matrix inequality equivalent to abc](markscale.md). It uses the full rank decrease at **all** primes and the gcd of **maximal** minors, so it avoids presorting the primes by whether they divide $abc$.

## 4 · Why this distinction matters

Already $\operatorname{diag}(1,M)$ at separation $2d$ gives the scalar expression $B_M(d)$ after the appropriate normalization. Encoding one integer is easy. The additional content is that the **same prescribed array**, with no choice of degrees at the separate primes, realizes all three readings by regrouping. We can bound the error from changing primes uniformly in the triple. The remaining difficulty is to use the relation **between** the cuts to control height by truncated height.

[OpenAI, *The abc conjecture*, introductory outline and §§9–10][oai] uses the adelic comparison for tensors and develops other operations. The [AAC source theorem][aac] has the same arithmetic target. The test here makes one shared target visible through the two price formalisms. It does not reconstruct either proof of the estimate. The prime-dependent normalization in (1) is the independent-rate test. A single law at one positive rate need not use that same rate simultaneously at every prime in this calculation.

[oai]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-abc-conjecture-December-11-2026/paper.pdf
[aac]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/Abc.lean#L18-L34
