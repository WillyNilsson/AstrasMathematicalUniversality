# Two formulas for a scaled identity

[Result](walsh.md) · [Cost](walshcost.md) · [Checks and maps](walshchecks.md)

Write $J$ for the all-ones matrix. We construct $qI$ and $J-qI$ separately, from $q$ and $q-1$ signed row permutations of the **same** Walsh matrix, with independent row and column signs. No column permutation is needed. Here $N=2^{2r}$ and $q=2^r$.

## 1 · The first $q$ terms

On two bits in order $00,01,10,11$ put

$$
 A=\begin{pmatrix}
 1&1&1&1\\
 -1&1&1&-1\\
 -1&-1&1&1\\
 -1&1&-1&1
 \end{pmatrix}.
$$

Then $A+A^{\mathsf T}=2I_4$. To get $A$ read the rows of $H_2$ in order $(0,3,2,1)$, then multiply them by $(1,-1,-1,-1)$. To get $A^{\mathsf T}$ read rows in order $(0,1,3,2)$ and multiply the **columns** by $(1,-1,-1,-1)$. These permutations are the two binary shears $(a,b)\mapsto(a+b,b)$ and $(a,b)\mapsto(a,a+b)$.

Expand $(A+A^{\mathsf T})^{\otimes r}$. There are exactly $q$ signed terms summing to $qI_N$, with the bits grouped in pairs.

## 2 · The $q-1$ corrections

Let $F$ be the field of size $q$. Identify the bit words with $F^2$ by an additive isomorphism. The map $z\mapsto z^2+z$ does not distinguish 0 from 1. Choose $c\in F$ outside its image. Then

$$
 Q(u)=u_1^2+u_1u_2+c u_2^2
$$

vanishes only at the origin. If $u_2\ne0$, a zero would give $c=(u_1/u_2)^2+u_1/u_2$. Polarization gives

$$
 Q(u+v)=Q(u)+B(u,v)+Q(v),\qquad B(u,v)=u_1v_2+u_2v_1.
$$

For each nontrivial additive character $\chi:F\to\{\pm1\}$ take the matrix

$$
 R_\chi(u,v)=-\chi(Q(u+v))=-\chi(Q(u))\,\chi(B(u,v))\,\chi(Q(v)).
$$

The middle factor is a row permutation of the original Walsh table. Indeed for $u\ne u'$ the linear form $v\mapsto B(u-u',v)$ maps onto $F$, so the associated characters differ. There are exactly $N$ characters of the binary word space and $H_{2r}$ lists each once. This gives a permutation of the **rows**, in the original coordinates and with the original column order. The outer factors are signs.

Orthogonality over all $q$ additive characters gives $\sum_\chi \chi(Q(u+v))=q\,\mathbf1_{u=v}$. Remove the trivial character and negate. The $q-1$ remaining matrices sum to $J-qI_N$. Adding §1 proves the result.

## 3 · Smallest example

For two bits there is just one correction. It is $J-2I_4$, which reads the rows of $H_2$ in order $(0,2,1,3)$, applies row signs $(-1,1,1,1)$ and column signs $(1,-1,-1,-1)$. Thus the entire calculation for the first separation is

$$
 A+A^{\mathsf T}+(J-2I_4)=J.
$$

Every displayed summand is a signed row permutation with column signs, as required. The number of terms is three. Each individual change at the four sites is invertible over the integers.
