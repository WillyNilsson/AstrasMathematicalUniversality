# V88 · Reading a joint geometric orbit from one prime

[Finite certificate](lossgridproof.md) · [Forcing a prescribed choice](markers.md) · [Scope and checks](lossgridchecks.md)

**Claim for review.** Given exact optimized first-order losses on ground tensors at one completely split prime, a finite list of ordinary geometric values on the larger field can be recovered **up to one common field automorphism**. The resulting list can be checked for consistency from the observations alone. The number of tests is finite independently of how close distinct readings may be. No computational access to an exact real loss is assumed in practice.

## 1 · What is given

Use the field, ordinary extension $h$ of $H$, local integral basis, compact price family and one-place bound (49) of [the complementary trace theorem](tracegap.md). Write $Z$ for the places over $v$, $q=|Z|$, $\ell=-\log|\pi|_v$ for a ground uniformizer. We know the arithmetic input data and can query $D$ on nonzero integral **ground** tensors. We do not use a local maximizing price, its law, $H$ or $h$ as observations. The definition of $D$ itself uses $H$.

Let $C_1,\ldots,C_b$ be nonzero integral $L$-tensors at positive widths $W_j$, with $b\ge 1$. For a table of nonnegative integers $m=(m_{jt})$, $1\le j\le b$, $t\in Z$, choose $u_j\in O_L\setminus\{0\}$ by CRT with $-\log|u_j|_t=\ell m_{jt}$. Set
$$
          F(m)=\ell^{-1} D\!\left(\bigotimes_j E(u_j C_j)\right).
$$
Use **separate** trace tags on each $C_j$ and then form the product over $K$. A single trace of the product has a different meaning.

For each $z\in Z$ put
$$
 A_{z,jt}=\sum_{\sigma:\sigma^{-1}z=t}
       \frac{\exp(h(\sigma C_j)/W_j)}{\sum_\tau \exp(h(\tau C_j)/W_j)} .
$$
Each block $j$ is a probability vector. These are the unknown rows to be measured.

## 2 · A finite test with its own certificate

For $0\le m_{jt}\le q(q-1)$ read the one-step increments
$$
     r_{jt}(m)=F(m+e_{jt})-F(m),\qquad \delta_j(m)=1-\sum_t r_{jt}(m).
$$
Here $e_{jt}$ is a single coordinate unit. The following hold even at a nonsplit place.

* Every increment is nonnegative. At every base $m$, **one** $z$ satisfies $r_{jt}\le A_{z,jt}$ for every $j,t$. In particular $\delta_j\ge0$. The exact sum of the absolute errors in block $j$ relative to this row is $\delta_j$.
* Accept a base if $\sum_{j,t}r_{jt}=b$. Every accepted base gives $r_{jt}=A_{z,jt}$ for a single $z$ on the whole list.
* At least one base in the indicated box is accepted. Counting a baseline and all increments separately gives an upper bound of
$$
                (1+bq)\big(q(q-1)+1\big)^{bq}
$$
ground queries for this part. The query coordinates can reach $q(q-1)+1$. [The box proof](lossgridproof.md) also gives a randomized option with a checkable answer. Finiteness of the box does not imply a small deterministic search.

## 3 · Restoring the absolute values

Each trace $X_j=E(C_j)$ has ordinary value $W_j\log Z_j$, with $Z_j=\sum_\tau\exp(h(\tau C_j)/W_j)$. Use two more ground queries per tensor:
$$
         c_j=\frac{D(\mathbf1\oplus\pi X_j)-D(\mathbf1\oplus X_j)}{\ell}
             =\frac{Z_j}{1+Z_j}.
$$
Here $\mathbf1$ is a one-entry unit on the same support, with ordinary value and individual loss zero. The [weighted loss formula](frequency.md) proves the equality since multiplication by $\pi$ raises the loss at every finite-loss price by $\ell$ and leaves the ordinary value unchanged. The coefficient is strictly between zero and one.

Now assume complete splitting and fix $w\in Z$. For an accepted base put
$$
     \boxed{\quad h^\circ(\sigma C_j)
            :=W_j\log\left(\frac{c_j}{1-c_j}\,r_{j,\sigma^{-1}w}\right)
              =h(\rho\sigma C_j)\quad}                                      \tag{56}
$$
where $z=\rho w$. Indeed $\tau^{-1}z=\sigma^{-1}w$ has the unique solution $\tau=\rho\sigma$. This gives the entire array of readings for **one** common orientation. Applying all left substitutions gives the whole joint orbit. We do not choose a different maximizing extension on each $C_j$.

For an unaccepted base with positive $r_{jt}$, the corresponding log estimate is low by at most $W_j\log(1+\delta_j/r_{jt})\le W_j\delta_j/r_{jt}$ with exact $c_j$. This comparison also uses a common orientation. For nonsplit $v$ we recover sums over fibers, without the individual logarithms in (56).

## 4 · Meaning of the test

The larger-field orbit as a mathematical object was already fixed by $H$ and ordinary extension. The point here is the **restricted numerical data** that suffice. This recovery uses one-step differences in first-order losses. It does not evaluate ordinary prices of powered traces or fit the law of any sampled optimizer. The same test applies to different compact families satisfying (49). They may return different orientations.

The number of different rows up to translations in (56), counting distinct simultaneous readings on all $j,\sigma$, is at most the number of extensions. Its supremum over finite input lists is the number of extensions, since finitely many distinct functions can be distinguished on finitely many inputs. Constant placements and denominators can be removed by ordinary invariance and nonzero scalar clearing. Failure to see a distinction on one list does not certify uniqueness over the field.

[Prescribing a place class](markers.md) instead of accepting any orientation uses a separating input. That argument also gives an exact minimum number of local rules on a particular catalogue. It addresses a different question from the finite recovery above, which needs no such input in advance.
