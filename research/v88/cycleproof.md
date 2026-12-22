# V88 · From a separating inequality to a finite cycle of integral arrays

[Statement](cycle.md) · [Local laws](cyclelaw.md) · [Geometry and rate](cyclebase.md) · [Examples](cycleexamples.md)

## 1 · What is separated?

For a choice $C$ and every observed place and nonzero integral placed input put
$$
      r_C(v,T)=n_v\int P(T)/\lambda_C\,d\mu_{C,v}.
$$
Include every placement, with products using one price sample at a place. Dividing by the rate has no effect on a comparison within a choice. At fixed parameters, equality of these profiles identifies the laws by [the local approximation lemma](cyclelaw.md). Their images are compact and convex if the given sets of laws are. Write $K_i$ for the **closed convex hull** of the profiles of $\mathcal C_i$ in coordinate topology. These hulls are compact because each coordinate lies in a fixed compact interval. [The parameter argument](cyclebase.md) shows that even in the varying-parameter case a common profile in all the hulls gives an actual common choice under the stated assumptions.

Suppose there is no such profile. A finite list of coordinates already suffices to separate the families. Indeed in $\prod_i K_i$ the equalities of adjacent profiles on one coordinate give closed conditions with empty common intersection. Compactness gives a finite sublist. Project each $K_i$ to these coordinates, indexed by $a=1,\ldots,l$, and continue to write $K_i$ for that finite-dimensional compact convex set.

## 2 · Nonnegative integer powers and a strict negative sum

Take an independently chosen $x_i\in K_i$ for each family and consider the array of differences $(x_{i,a}-x_{i-1,a})_{i,a}$ with indices cyclic. Its image is compact, convex and misses the nonnegative orthant. Otherwise the cyclic inequalities force equality coordinate by coordinate. Strict separation and rational approximation give **nonnegative integers** $w_{i,a}$ such that
$$
     \sum_i M_i<0,\qquad
     M_i=\max_{x\in K_i}\langle w_i-w_{i+1},x\rangle .
\tag{69}
$$
Indeed the separating functional is nonnegative on the orthant, and reindexing gives (69). The maximum over choices of the **sum** is the sum of these maxima because different families have independent choices. No independence of coordinates within a profile is used. See [CycleProfiles](lean/V88/CycleProfiles.lean) and [CycleSeparate](lean/V88/CycleSeparate.lean).

A scalar shift now turns the negative total into a strict inequality at each edge. Fix an observed finite place $v_0$ over $p$ and let $\beta=n_{v_0}\log p/e_{v_0}>0$. Take a positive integer $r$ and nonnegative integers $c_i$ with $c_{m+1}=c_1$ satisfying
$$
        rM_i-\beta c_i+\beta c_{i+1}<-1\qquad\text{for every }i .
$$
For existence let $\bar M$ be the negative average, let $f_1=0$ and $f_{i+1}=f_i+M_i-\bar M$. Then $f_{m+1}=0$. Take $r(-\bar M)>1+\beta$ and $c_i=\lfloor r(\max f-f_i)/\beta\rfloor$. The edge equals $r\bar M$ up to an error strictly less than $\beta$. The number 1 here provides room for the finite approximations below.

## 3 · Realizing one coordinate at a finite place

Use a common distinguished point $o$ and present $T$ as a row there, adding a dummy leg if necessary. Keep all original positions. Use the same column format for a single-entry tensor $J$ with entry 1. With $U$ the identity record and $E_t$ a column of generators of $\mathfrak p_v^t$, compare
$$
       V_t=[T; E_t U],\qquad Z_t=[J; E_t U].
$$
Both have full column rank. Away from $v$ each is integrally row-equivalent to $U$. At $v$ the two prices approach $P(T)$ and 0 uniformly by [the stack proof](orderproof.md#3--passing-to-the-normalized-choice). That proof uses only integral projection and a soft bound here. Its uniformity persists when the rate varies in a compact subset of $(0,\infty)$ since the scalar suppression has exponent at least $t\lambda_{\min}\log p/e_v$. No normalization of the two prices is needed. Consequently the weighted finite difference divided by the rate approaches $r_C(v,T)$ uniformly on all the families.

To contribute the shift $-\beta c_i$, use a column of generators of $\mathfrak p_{v_0}^{c_i}$ as a separate factor, with no other nontrivial legs. The local equivalence with a scalar of minimum order, together with the scalar law, gives exactly that divided difference relative to a unit column. Use the unit column at exponent zero. This also works for a nonprincipal prime.

## 4 · Realizing one coordinate at infinity when all places are tested

Let $v$ be an infinite place. Take $\alpha\in O_K$ tending to infinity in absolute value at $v$ and tending to zero at all other infinite places. For one infinite place use positive integers. With several, use units along a ray in the log hyperplane as in [the earlier construction](readall.md). Compare
$$
         V_\alpha=[U;\alpha T],\qquad Z_\alpha=[U;\alpha J].
$$
At **every finite place** both are integrally equivalent to $U$. At $v$ each value is the second block's price plus $o(1)$ and the two scalar terms cancel. At all other infinite places both values tend to $P(U)$. These statements are uniform by [the archimedean stack bound](recordproof.md). The widths are bounded above on the fixed support, $\lambda$ is bounded away from zero and all fixed nonzero input prices are in compact intervals by projection and the stated upper bounds. The divided total difference tends to $r_C(v,T)$. No artificial constraint on an unobserved infinite place is imposed. This version observes **all** places.

## 5 · Putting everything in the same format

For each coordinate $a$ take the two arrays $V_a,Z_a$ just constructed at one sufficiently late finite stage. In array $i$ use $r w_{i,a}$ copies of $V_a$ and $r(\max_j w_{j,a}-w_{i,a})$ copies of $Z_a$, multiplying by tensor product. The common number of copies keeps the column format fixed across the cycle. Input differences use $V_a$ minus $Z_a$ only. For the finite part include the scalar shifts from §3 and apply [the simultaneous integral presentation](tight.md) to the entire finite list of products, with identity frame. If that part has no nontrivial columns, the unit one-column frame suffices. This preserves the finite values and makes all infinite contributions agree exactly. In the finite-only version this also equalizes the absolute-sum, house and Frobenius budgets. In the all-place version multiply the infinite-place test products of §4 **after** matching the finite part. They are required to keep their infinite differences.

Every array still has full column rank at $o$ since tensor products of full-column-rank maps have that rank, with a possible common permutation of columns. Rows may be padded by zeros. At every omitted finite place the row maps are equivalences. The number of factors is finite. Thus the uniform approximation errors can be made so small that for each $i$ and every $C\in\mathcal C_i$,
$$
  \frac{\Delta_C(X_i,X_{i+1})}{\lambda_C}
  \le r\langle w_i-w_{i+1},r_C\rangle-\beta c_i+\beta c_{i+1}
                   +\tfrac12
  \le -\tfrac12 .
$$
This gives (66). Conversely for a common point of the closed convex hulls there can be no strict cycle, even before the parameter argument. For every fixed array list the divided differences are finite linear combinations of coordinates. A strict inequality for all members of a compact family is uniformly strict, hence persists on its closed convex hull. At a common profile the sum around the cycle would be zero.

This is an existence proof. It can require very large tensor powers. The bounds on the degree of the field and the number of copies in [the order experiment](ordercut.md) have a different role.
