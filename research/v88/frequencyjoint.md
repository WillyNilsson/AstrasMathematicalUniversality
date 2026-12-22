# V88 · When does one rule achieve every individual optimum?

[Formula](frequency.md) · [Proof](frequencyproof.md) · [Formal scope](frequencychecks.md)

## 1 · A numerical test

Suppose every input occurs, so all $a_i>0$, and $D(X_i)<\infty$ for every input. Then
$$
 D(X)=\sum_i a_i D(X_i)
 \quad\Longleftrightarrow\quad
 \exists P\in\mathcal P,\quad D_P(X_i)=D(X_i)\ \text{for all }i. \tag{48}
$$
Indeed, a minimizer of (46) at equality has to achieve each minimum. The converse follows by using the common minimizer. If the left side exceeds the right by a finite $\delta$, one minimizing choice has excess at most $\delta/a_i$ at every input $i$. No selection compatible with unrelated moment or symmetry requirements is implied.

Equivalently one can test $D(\bigotimes_i X_i)=\sum_i D(X_i)$. Thus **additivity of the optimized loss on products** characterizes existence of one optimizer on an entire class when it holds for every finite product from the class. For each member with finite optimum the set of minimizing prices is the intersection of closed finite-radius tests. A member with infinite optimum imposes no condition for optimality. Use the finite intersection property on all finite-optimum members. In the other direction a common optimizer and product additivity of each $D_P$ give equality.

## 2 · Zero loss and simultaneous reduction

Here take the full nonempty price family and $N_v(X_i)=1$ for each input. Write $T=\bigotimes_i X_i$, and let $D_j$ denote the two crossing wires of [anchors](anchors.md) at positions $\pm je_1,\pm je_2$ with alphabet $2^j$. The letter $D$ applied to an argument still denotes the optimized loss. The following are equivalent.

* $D(T)=0$. Equivalently $D(X)=0$ for the expression with positive weights in §1.
* A **single** local price has $P(X_i;ry_i)=rH(X_i;y_i)$ at every positive radius and every input.
* A **single** ordinary residue-field plane geometry $G$ is dominated by lifts, meaning $G(\bar U)\le H(U)$ for every norm-one $v$-integral lift, and $G(\bar X_i)=H(X_i)$ for all $i$.
* For every $m,j\ge1$ and every $v$-integral $U$ reducing to $\overline{(T D_j)^m}$, one has $H(U)\ge m(H(T)+H(D_j))$.

The first two conditions are equivalent by nonnegativity, monotonicity and (46). The spatial derivative at zero of the price in the second gives the third by [anchors §3](anchors.md). A residue geometry as in the third gives the fourth by the exact value of wires and product additivity.

For the converse apply [the decomposition formula](minorants.md) for $p_{v,\lambda}$ to $(T D_j)^m$ at any fixed $\lambda>0$. Retain the summands of norm at least one. Their sum $U$ differs from the original by terms of norm strictly below one, hence is $v$-integral with the specified reduction. Its cost under $H$ is bounded above by the soft sum of the retained costs $H+\lambda\log N_v$, since their corrections are nonnegative. By the fourth condition this is at least the full target value as a lower bound on the decomposition cost. The singleton gives the matching upper bound. Thus $p_{v,\lambda}(T D_j)=H(T)+H(D_j)$ for every $j$. Formula (1) of [anchors](anchors.md) now gives $B_{v,\lambda}(T)=H(T)$ at every rate. This proves zero loss. This argument imposes equality on the indicated inputs. It does not lift a prescribed residue geometry on all tensors.

## 3 · Why finite rates contain more information

On two points at distance one compare the integral matrices
$$
 U=\operatorname{diag}(1,p,p^3),\qquad V=\operatorname{diag}(1,p^2,p^2)
$$
over $\mathbb Q$ for a prime $p$. They have rank three, rank one modulo $p$, and the same determinant. Every ordinary flat gives both $\log 3$. For the place $p$ both losses equal $4\log(p)/3$ by the scalar block formula. At all other finite places both losses are zero. Substituting either for the same leaf in a fixed expression preserves every first-order result above, since the individual losses agree **at each choice**.

Nevertheless for $\lambda>0$, $x=p^{-\lambda}$, the exponentials of the local prices at $p$ differ by
$$
 1+x+x^3-(1+2x^2)=x(1-x)^2>0 .
$$
The direct-sum calculation is the same one as [OpenAI's two-entry example][adl]. This is a distinction between the observables on two actual inputs. It does not exhibit different global geometries, nor different laws with identical data on all inputs.

[adl]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf#page=7
