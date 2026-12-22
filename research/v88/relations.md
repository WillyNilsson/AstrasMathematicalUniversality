# V88 · When the complete helper is strictly too expensive

RELATION-088. Hand argument with [finite checks](../../diagnostics/relations88.py). We use the notation and copying rule of [relay.md](relay.md) and [linear.md](linear.md). The argument uses integer matrices and applies to both geometric prices there.

The checks include 639 exact polynomial identities or column tests, a two-coordinate irregular example with 162 labeled requests recovered after 165 collisions across five families, and all 180 full-support biregular relations on labeled alphabets of sizes at most four on each side. In the last test, 16 are complete, 44 other relations have a degree-one side and 120 fall in the remaining degree class. These tests check algebra and incidence, without evaluating an unknown tensor price.

## 1 · Statement

Let $E\subsetneq[q]\times[r]$ be nonempty, with colors numbered from zero. At $0,x,y$ place
$$
T_E=\sum_{(i,j)\in E}e_{ij}\otimes e_i\otimes e_j .
$$
Use the actual alphabets, with no isolated colors. Put
$$
u=\log q,\qquad v=\log r,\qquad h_0=\log|E|,\qquad J=u+v-h_0>0.
$$
Write $W_x=V(\{0,x,z\})$, $W_y=V(\{0,y,z\})$. The bill for the complete helper at $z$ is
$$
 F(z)=uW_x+vW_y-J\|z\|.
$$

Suppose each column has at least $a$ allowed rows, with $2\le a<q$. Choose a corner as in [linear.md §3](linear.md), with $A\in[0,z]$, $B\in[x,z]$, $c=\|A-B\|$ and $d=V(\{A,B,z\})-c>0$. Assume the hull after replacing the path $A,z,B$ by its chord has width $W_x-d$. Then
$$
\boxed{P(T_E)\le F(z)-d\log\left(1+\frac{(q-a+1)^{-c/d}}{q-1}\right).}
\tag{1}
$$
This uses only the $x$ corner. One may interchange rows and columns. For the six pairs [linear.md](linear.md) uses both corners at once, giving the stronger numerical bound there.

## 2 · Isolating labeled copies for an arbitrary relation

Write $\gamma=qr/|E|$. For large $n$ use $h=\lfloor\gamma^n/n\rfloor$ labels. Take $n$ families. In each family $b$, for each label $\ell$, choose independent uniform permutations of the $q$ row colors and of the $r$ column colors separately at each coordinate. Denote the resulting map on word pairs by $\phi_{b\ell}$. All choices across labels and families are independent.

For each fixed pair $w\in E^n$ and label $\ell$, we want the point $\phi_{b\ell}(w)$ to lie in no $\phi_{b\ell'}(E^n)$ for $\ell'\ne\ell$ in at least one family. Conditional on $\phi_{b\ell}$, any one of the other images contains that point with probability $\gamma^{-n}$. Thus the failure probability in a family is at most $(h-1)\gamma^{-n}\le1/n$. Failure in all families has probability at most $n^{-n}$. A union bound over $h|E|^n\le(qr)^n$ requests gives a simultaneous choice for $n>qr$ sufficiently large. Assign each $(\ell,w)$ to its first successful family.

For a fixed family the assigned images are distinct. Define $U_b$ with one term per assigned request. It carries the image word pair at $0$, the separate image words at $x,y$ and the label $\ell$ at $0,z$. Skip empty families. Then
$$
 nP(T_E)+\|z\|\log h\le\max_b P(U_b)+O(\log n).
\tag{2}
$$

To see this, fix $0<\epsilon<1$ and append the label at $\epsilon x,\epsilon y$ by copying from $0,z$. Write $W_\epsilon=V(\{0,z,\epsilon x,\epsilon y\})$. With these tags fixed, let $p_b(s)$ be the price when just the two word legs are at $sx,sy$. We have
$$
 p_b(0)\le W_\epsilon\log h,\qquad p_b(1)\le P(U_b)+(W_\epsilon-\|z\|)\log h .
$$
The first bound allows unused labels. At $s=\epsilon$, invert the label-dependent permutations locally on both word legs and at the origin. Sum over the at most $n$ families. Every request occurs exactly once, so the result is the shared $h$-label times $T_E^{\otimes n}$ at scale $\epsilon$. The ordinary sum bound and convexity give
$$
 W_\epsilon\log h+\epsilon nP(T_E)
 \le \max_b p_b(\epsilon)+O(\log n)
 \le W_\epsilon\log h+\epsilon\big(\max_b P(U_b)-\|z\|\log h\big)+O(\log n).
$$
This proves (2). No automorphisms of the relation were required.

## 3 · Testing every shifted column

Use $m=q-a$. Calculations with a formal variable $t$ in this section only describe integer matrices by their coefficients. No valuation on an extension field is needed. Associate to row color $i$ the column vector
$$
 v_i(t)=(1,t^i,t^{2i},\ldots,t^{mi})^{\mathsf T}.
$$
At $z$ retain the full column word. For a label, a coordinate and its image column $j$, let $S$ be the set of forbidden image rows in that column of the permuted relation. It has at most $m$ elements. Use the coefficients of
$$
 f(T)=\prod_{\alpha\in S}(T-t^\alpha)
$$
as a row on $v_i(t)$, padding with zeros. The result $f(t^i)$ is zero on a forbidden pair. On an allowed pair its lowest nonzero coefficient in $t$ is $1$ or $-1$, since every factor is a difference of two distinct monomials. Apply the product of the $n$ coordinate tests as one row per label in the family. For an assigned image exactly its own label passes.

Here is how to perform this with a shorter list of row vectors. At each coordinate omit one color $o$, keeping the other $q-1$. Among the retained colors fix $m+1\le q-1$ distinct ones. Let $D_o(t)$ be the determinant of their vector columns in a fixed order. The Vandermonde product formula gives a nonzero polynomial with lowest coefficient $1$ or $-1$. Put $R(t)=\prod_o D_o(t)$, independent of the input and omissions.

Each $R(t)v_i(t)$ is a polynomial linear combination over $\mathbb Z[t]$ of retained vectors. For $i\ne o$ use the single coefficient $R(t)$. For $i=o$, Cramer's determinant identity for the $m+1$ fixed columns, multiplied by $\prod_{o'\ne o}D_{o'}(t)$, gives at most $m+1$ terms. This identity involves no division. All degrees are bounded in terms of $q$.

As in [linear.md §3](linear.md), fix $0<p<1/q$ and $k_n=\lfloor pn\rfloor$. One uniformly random omission pattern has exactly $k_n$ omissions on a given word with probability
$$
 r_n=\binom n{k_n}(1/q)^{k_n}(1-1/q)^{n-k_n}.
$$
Use $\lceil(n\log q+1)/r_n\rceil$ independent patterns and a union bound to cover every word. Listing all $(q-1)^n$ retained product words of each pattern gives a list of size $M_n$ with
$$
 \log M_n\le n[u-H(p)+p\log(q-1)]+o(n).
$$
Thus the product vector multiplied by $R(t)^n$ uses at most $(m+1)^{k_n}$ terms from this list, with polynomial coefficients of degree $O(n)$.

## 4 · Paying the bill over the original ring

Share the full input row word at $0,x,A,B$, and the full column word at $0,y,z$. Supply a selector of size $(m+1)^{k_n}$ at $A,B$. They know the row word and the selector, so both can compute the list index of the selected term in its chosen expansion. Pad unused positions and later give them coefficient zero. Copy this index from $A,B$ to $z$. Up to this point all data are classical and have total price at most
$$
 n u(W_x-d)+n v W_y + k_n c\log(m+1)+d\log M_n.
\tag{3}
$$

Use the polynomial coefficient of the selected term at $A$ and erase the temporary registers at $A,B$. At $z$ compute the polynomial tests of §3 on the selected list word and the full column word, producing a vector indexed by the labels. By the expansion identity, summing over the selector gives exactly the desired tests on the input word times $R(t)^n$. At $0$ we know the full word pair. Discard unless it is an assigned image in this family, then attach its unique label.

For each remaining image the coefficient in the surviving label is a product of $R(t)^n$ and its passing test. Write $\sigma t^\nu$ for its lowest term, with $\sigma=\pm1$ and $0\le \nu\le Cn$ for some fixed integer $C$ depending only on the alphabet. At $0$ multiply that image by $\sigma t^{Cn-\nu}$. Now the coefficient of $t^{Cn}$ in the entire output is $U_b$. This alignment is done after accounting for the full polynomial sum over the selector.

To take this coefficient, expand each of the fixed number of local polynomial maps by powers of $t$. The desired coefficient is a sum of only polynomially many products of ordinary local **integer** matrices. Degree bounds and the number of sites are independent of the exponentially many labels and word choices apart from the stated linear dependence on $n$. Integer matrices are permitted by the [local matrix lemma](rigidity.md) on the AAC side and by ordinary restriction on the field side. Thus the sum bound adds $O(\log n)$ to (3). The argument also works when different registers happen to be at the same site.

Apply (2), divide by $n$ and use $\log h/n\to J$. The saving is at least
$$
 d H(p)-p[d\log(q-1)+c\log(m+1)] .
$$
The maximizer $p=1/(1+(q-1)(m+1)^{c/d})$ gives (1). If $c=0$ the same conclusion follows by taking $p\uparrow1/q$.

## 5 · Equality and strictness for biregular relations

Suppose $x,y$ are linearly independent. Assume the relation is biregular, meaning all rows have the same size and all columns have the same size.

* For the complete relation, $T_E$ is the product of two independent wires after regrouping at $0$. The helper $z=0$ attains its exact price.
* If each column has a unique allowed row, write $r=qb$ with $b$ the common row size. Renaming each column by its row and its index within that row factors the tensor into a shared $q$-label at $0,x,y$ and an independent $b$-wire at $0,y$. The exact price is $\log q\,V(\{0,x,y\})+\log b\,\|y\|$. The helper $z=y$ attains it. The row case is symmetric.
* In every other case, if a minimizing single helper is nonzero, at least one of the triangles $0,x,z$ or $0,y,z$ is nondegenerate. In that triangle choose a small equal-side corner at $z$. Both minimum degrees are at least two. Apply (1) on the available side. This strictly beats the optimum over all complete helpers of [relay.md](relay.md).

The last assertion leaves the case of a zero minimizing helper open in general. It makes no claim that every possible coding procedure has been optimized.
