# V88 · How to recognize the original family inside its span

[Question](linearspan.md) · [The spectra of the span](threespectra.md)

## 1 · The coefficient table

Use $c=a+b$ and count how many colors see each of the six pairs of inputs. A nonzero entry requires exactly two inputs per color. Since every input occurs $m$ times, the counts of any pair and its complement are equal. Write $i,j,k$ for the respective common counts of the pairs $01,02,03$ and their complements. They are nonnegative integers of sum $m$. Every such triple occurs. Once the sign of the permutation grouping by colors is removed, the coefficient is
$$
 a^i(-b)^j(-c)^k .
$$
View this as a symmetric table $f$ on words of length $m$ over the three letters $1,2,3$ with counts $i,j,k$. The sign removed is fixed by the indices and independent of $a,b$. The recurrence
$$
 f(1w)-f(2w)+f(3w)=0 \qquad(|w|=m-1)
 \tag{1}
$$
holds throughout the span. Conversely this recurrence determines the whole table from its $m+1$ entries with $i=0$. Those entries, up to a common sign, evaluate the monomials $b^j c^{m-j}$. Taking $a=1$ and $m+1$ different positive integers $b$ gives an invertible Vandermonde system on $b/(1+b)$. Thus the linear span of the positive primitive tests is exactly the space of these tables, with zero elsewhere and the prescribed permutation signs restored. Equivalently its members are obtained by applying **any one** rational linear functional on the degree-$m$ binary forms in $b,c$ to all the entries.

This space is stable under permutations of the legs. One way to see it is to start with arbitrary four vectors of rank two. The three complementary minor products obey (1) on every contraction by the two-by-four Plücker relation. A permutation of the columns permutes the four legs, up to one sign fixed by the degrees.

## 2 · Which tables are genuinely powers?

For a nonzero table in the span form the three-row matrix
$$
 F_{i,w}=f(iw),\quad |w|=m-1 .
$$
Then $\operatorname{rank}F=1$ if and only if $f(w)=u\prod_{i\text{ in }w}d_i$ for some nonzero scalar $u$ and some nonzero vector $d$ with $d_1-d_2+d_3=0$. Here letters are counted with multiplicity. Indeed fix a nonzero column $d$ of $F$. Vanishing minors give $f(ix)d_j=f(jx)d_i$. Use cyclic symmetry to replace each letter in turn by a chosen letter $j$ with $d_j\ne0$. This proves the product formula. Relation (1) applied to the chosen column gives the additive relation. Conversely a product has vanishing minors. See [RankOneWord](lean/V88/RankOneWord.lean) and [WordLine](lean/V88/WordLine.lean), which do not divide by any factorial.

Over $\mathbb Q$ rescale $d$ to a primitive integer triple. The product table is primitive since it contains the three pure $m$-th powers of these entries and they have gcd one. Thus for an integral primitive array the remaining common scalar is $\pm1$. If all three entries are nonzero then, up to sign, their absolute values are a primitive addition triple, since one of the three signed summands of $d_1-d_2+d_3=0$ has the opposite sign from the other two. The three complementary pairs may be permuted arbitrarily by permuting the legs. For instance interchanging inputs 1 and 2 sends $(d_1,d_2,d_3)$ to $(d_2,d_1,-d_3)$, and interchanging inputs 2 and 3 sends it to $(-d_1,d_3,d_2)$. These permutations act on the signed summands by permutation up to overall sign. This gives exactly the nondegenerate marked arrays, up to these conventions.

In particular the distinction is directly testable on coefficients of **one** array. Positivity or nonvanishing alone would not ensure the quadratic relations.
