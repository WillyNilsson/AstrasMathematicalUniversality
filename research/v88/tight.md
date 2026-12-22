# V88 · Keeping the arithmetic rows while fixing the value at infinity

[Earlier pair construction](matched.md) · [Lean and independent checks](tightchecks.md) · [Why an optimum can differ from a law](sumgap.md)

**Hand theorem with the algebraic core in Lean.** A new choice of rows can preserve exactly what the primes see and make the part at infinity independent of the optimizing witness. The second assertion requires a reference array of known value at infinity. Full column rank gives a canonical example.

## 1 · What is stronger than matching two Gram matrices?

Suppose a family of rules gives the same archimedean contribution to two arrays for each fixed rule. This is enough for comparison under a fixed rule. It can fail after separate optimizations. For example, take two rules with finite scores $(1,0)$ on the first array and $(0,2)$ on the second, indexed by rule. Their separate maxima order the second above the first. Adding $(3,0)$ on **both** changes the maxima to $4,3$. This illustrates the quantifiers only.

Here is a way to make the added term one and the same number for every rule. Fix a number field $K$ with integers $O$ and let $R$ be a fixed nonzero integral reference array, written as $m$ independent rows at one point. All other coordinates and their positions are kept. Suppose finitely many arrays have the form
$$
 X_s=A_sR,\qquad A_s\in O^{l_s\times m},\qquad \operatorname{rank}_K A_s=m.
$$
Write $d=[K:\mathbb Q]$, $l=\sum_s l_s$. One may take $R$ to be the identity from all other indices to the distinguished one for any collection of full-column-rank arrays. More generally the rows of $R$ need only be a common frame as specified.

There are integral $B_s$, each with $12l(2+d^2m^2)$ rows and $m$ columns, with the following simultaneous properties.

1. For each $s$ the rows of $B_s$ generate exactly the same $O$-module as those of $A_s$.
2. For every embedding $\sigma:K\to\mathbb C$,
   $$
       \sigma(B_s)^*\sigma(B_s)=\gamma_\sigma I_m,\quad
       \gamma_\sigma>0
   \tag{51}
   $$
   with the same $\gamma_\sigma$ for all $s$.
3. For each degree $q=1,2,3$ and every row function $f$ satisfying $f(tx)=t^qf(x)$ for nonnegative integers $t$, the sum of $f$ over the rows of $B_sR$ is independent of $s$.

Property 3 includes each archimedean entrywise absolute sum, sum of squares and sum of cubes, and the sum of the houses in the chosen presentation. It does not assert that these sums have their original magnitudes. Property 1 does preserve each original finite price separately, including those of unpinned minorants, by the two integral row maps. It also preserves the ordinary geometric value. By (51) each embedding sends $B_s$ to a scalar times an isometry. The adjoint of the isometry is a contraction in the reverse direction, so the individual infinite log prices obey
$$
    P_\sigma(B_sR)=P_\sigma(R)+\tfrac{\lambda}{2}\log\gamma_\sigma .
\tag{52}
$$
This uses the individual scalar and contraction rules of [ADL Theorem A.1][adl]. In particular the term on the right is fixed across all choices when $R$ is an identity record, or a supported direct sum of products of wires. For an arbitrary $R$, (52) retains the dependence on $P_\sigma(R)$.

## 2 · Construction over the integers

Use an integral basis $\omega_1,\ldots,\omega_d$ of $O$. Pool the rows of all $A_s$, counting repetitions. Expand them as
$$
  x_i=\sum_{k=1}^{dm} z_{ik}a_k,\quad z_{ik}\in\mathbb Z,\qquad
  (a_k)_k=(\omega_e\,\mathbf e_j)_{e,j},
$$
where $\mathbf e_j$ are the standard coordinate rows. Choose $D\ge1$ a rational integer with $DO^m$ contained in every row module. This exists since each full-rank module has finite index in $O^m$. Use the two lists $v=v(D)$, $w=Dv(1)$ of [the twelve weights](matched.md). Both have power sums $12D,14D^2,18D^3$ through degree three. The first includes $D,D+1$, while every entry of the second is a multiple of $D$.

For each pooled row $i$ form two copies of $x_i$ and one row
$$
     z_{ik}a_h-z_{ih}a_k
$$
for **each ordered pair** $(k,h)$ including the diagonal. For output $s$, replace each such row by its twelve multiples by $w$, with just one exception. On the two copies of each original row belonging to $A_s$ use $v$ instead.

Every new row belongs to the intended module, and subtracting the copies weighted by $D+1,D$ recovers each generator. The construction therefore proves 1. Degree-$q$ sums agree separately for each set of twelve rows, proving 3 after right multiplication by $R$.

## 3 · Why it works even for non-real embeddings

For additive maps $L,M:O^m\to\mathbb C$ and one row $x=\sum z_k a_k$, expand and cancel the two mixed products in
$$
\begin{aligned}
  2L(x)M(x)&+\sum_{k,h} L(z_ka_h-z_ha_k) M(z_ka_h-z_ha_k)\\
  &=2\left(\sum_k z_k^2\right)\left(\sum_k L(a_k) M(a_k)\right).
\end{aligned}
\tag{53}
$$
This is the polarized Lagrange identity in the **integer coordinates**. The weight lists multiply both sides by $14D^2$. Use $L(x)=\overline{\sigma(x_j)}$ and $M(x)=\sigma(x_{j'})$. For $j\ne j'$ the last factor vanishes. For $j=j'$ summing the result over the pool proves (51) with
$$
 \gamma_\sigma=28D^2\left(\sum_{i,k}z_{ik}^2\right)
                    \left(\sum_e|\sigma(\omega_e)|^2\right).
$$
This is positive. No involution of $K$ acting as complex conjugation is used. Trying the same skew construction directly on complex coordinates fails. For $(1,i)$ the row $(i,-1)$ is a scalar multiple of the first and their Gram matrix has off-diagonal entry $2i$.

## 4 · Consequence for comparisons

Write $L_s$ for the smallest total finite loss on $X_s$ over an allowed family of choices. The family may bind the finite laws to the infinite ones. Assume a common positive rate, known geometric value and known infinite values of the frame throughout that family. These hypotheses hold for the two frames after (52). The optimized full margin on $B_sR$ is then the same constant minus $L_s$ for every $s$, because the infinite part is independent of the choice **before** maximizing. The same holds for the absolute-sum and Frobenius budgets by 3, with their own constants. Thus comparisons between the optimized arrays can recover the order of the finite losses even when the maximizing rules can change. One must still compare the actual admissible families of finite choices when passing from one source to another.

The row count is independent of $D$ and the sizes of the entries. Large coefficients and large common contributions at infinity are possible. Knowing that all the resulting margins are nonnegative would not rank them. The next step is to ask what can be recovered from their order alone.

[adl]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf#page=6
