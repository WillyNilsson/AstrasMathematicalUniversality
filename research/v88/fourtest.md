# V88 · Three four-by-four matrices suffice

**Status.** The two directions and sharp threshold are proved in the [separate Lean 4.36 build](fourchecks.md) for the explicit signed array below. The equivalence imports no proof of abc. A separate application imports the pinned AAC theorem. The connection to the general exterior powers is by hand.

## 1 · What is the test?

Take $0<a<b$ coprime integers and put $c=a+b$. Write down a four-input array whose inputs are bits. Just six entries are nonzero.

| Bit strings | Entry |
|---|---:|
| $0011,1100$ | $a$ |
| $0101,1010$ | $b$ |
| $0110,1001$ | $-c$ |

Read pairs of bits in lexicographic order. Form the three $4$ by $4$ matrices $X_1,X_2,X_3$ grouping $01|23$, $02|13$, $03|12$ respectively, with input positions numbered from 0. Negate the third matrix as a whole for a convenient sign convention. These are [three views of one array](lean/V88/OneArray.lean). This is also the two-color case of [the general marked construction](marks.md), as follows directly by taking the two complementary determinants for each allowed bit string.

Each matrix has rank four over $\mathbb Q$. At a prime $p$, reduce its entries modulo $p$ and compute ordinary rank $R_{J,p}$. Define
$$
 h=\tfrac14\log|\det X_3|,\qquad
 r=\sum_{J=1}^3\,\sum_{p\mid\det X_J}
       \log p\,\frac{\log(4/R_{J,p})}{\log4}.
$$
Every prime dividing the determinant is used. No prime is preclassified as a divisor of $abc$. The determinant in $h$ is that of the designated **third** cut, even when it is especially small.

Put
$$
 \tau=\frac{\log(4/3)}{\log 4},\qquad
 q_*=\frac{1}{1+3\tau}=0.6163114534\ldots .
$$

**Theorem.** Ordinary rational abc is equivalent to the following family of bounds. For every $q>q_*$ there exists a constant $C_q$ such that
$$
 \boxed{h\le C_q+q\,r}
$$
for every $0<a<b$ coprime. For **every** $0<q\le q_*$ this bound fails, without using abc. Thus given rational abc the coefficient range is exactly $q>q_*$. The strict inequality at the boundary matters. The matrix size never varies.

## 2 · Why the coefficient is less than one

Each cut has two determinant factors. For cut 1 they are $a$ and $a+2b$. The matrix loses three dimensions at a prime of $a$, and one dimension at a prime of $a+2b$ outside $a$. Those changes contribute respectively $1$ and $\tau$ times $\log p$. The other two cuts have the corresponding pairs $(b,2a+b)$ and $(c,b-a)$.

The second factors are not negligible at this size. Together the first and second factors record six distinguished positions on the rational line. A [classical degree-six identity](fourproof.md) lets a second application of abc control them. The extra charge explains why $q_*<1$. This gives no improvement to the exponent of ordinary abc, whose radical only counts the first three factors.

## 3 · What has been identified?

* [Lean proves](lean/V88/FourTest.lean) the matrix criterion equivalent to the precise rational statement in the AAC convention. It checks modular ranks for all primes, the actual prime support of each determinant, both covers used in the proof, and the obstruction at equality.
* [Lean also identifies](lean/V88/SharedAbc.lean) the very same criterion with the unmodified [OpenAI `OAI.NumberTheory.ABC.Conjecture`][basic], including the radical normalization.
* [The optional source application](lean/Source88.lean) uses [AAC `Theorems.abc`][aac] to obtain the exact matrix criterion and routes it back to that OpenAI statement. This use of an abc proof is separate from the iff proof.

The [earlier finite test](markscale.md) needed arbitrarily large fixed lengths to absorb the extra primes. Here we retain their arithmetic contribution at just one size. The result gives a common, independently testable **target**. It does not show that the full mechanisms of the two published proofs agree. In particular there is no reconstruction of their chosen global witnesses from these three matrices, or independent proof of abc from the two-site price axioms.

[Explanation of both directions](fourproof.md) · [Verification and review instructions](fourchecks.md) · [Why arbitrary positive mixtures behave differently](positive.md)

[basic]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ABC/Basic.lean
[aac]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/Abc.lean#L18-L34
