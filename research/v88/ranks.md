# V88 · The grouped rank theorem on actual matrices

RANK-SUM-088. [Slab.rank_sum](lean/V88/RankSum.lean) proves [slabs (1)](slabs.md) over every field, including finite fields. It uses ordinary Mathlib matrix ranks. This is a separate build in the [joint replay environment](lean/README.md).

Give the rows and columns strings of length $n$ on an alphabet of $l\ge2$ letters. Repetitions and absent strings are allowed. If agreeing at **even one position** forces the matrix entry to be zero, the sum of all row-group ranks and all column-group ranks is at most
$$
 \big((l-1)^n+1\big)\operatorname{rank} A.
$$
For each group take *all* the opposite indices in forming its submatrix. The result also includes $n=0$, with a single group on either side. As in [slabs](slabs.md), one row meeting all compatible groups attains equality.

## What changed in the formal proof?

The hand proof uses a degenerate pairing after passing to smaller groups. The Lean proof keeps everything inside one ambient vector space $V$. Write $h$ for dimension and $H=h(V)$. A row space $X$ and a column **annihilator** $P$ have interaction rank
$$
 r(X,P)=h(X)-h(X\cap P).
$$
Their two dimensions sum to $w(X,P)=h(X)+H-h(P)$. The pairing can be degenerate, so $X$ and $P$ are unrestricted.

At one position there are $l$ row subspaces $U_i\subseteq X$ and annihilators $Q_i\supseteq P$, with $U_i\subseteq Q_i$, $\bigcap U_i=0$, $\sum Q_i=V$. Put $D=l-1$ and
$$
 Z=\sum_i h(U_i)+\sum_i(H-h(Q_i)),\qquad f=w-r .
$$
[Position](lean/V88/Position.lean) proves the two inequalities
$$
 Z\le D f(X,P)+r(X,P),\qquad
 D\big(Z-D f(X,P)\big)\le\sum_{i,j} r(U_i,Q_j).
$$
Here are three details worth checking.

1. For a list $R$ write $E(R)=\sum_i h(R_i)-h(\sum_i R_i)$. This increases under simultaneous enlargement, by the dimension of the kernel of addition. [Excess](lean/V88/Excess.lean) instead proves it by inserting the spaces one at a time. Comparing $E(U_i+P)$ with $E(Q_i)$ yields the first inequality since $\sum h(U_i\cap P)\le D h(X\cap P)$.
2. [Distances](lean/V88/Distances.lean) proves $\sum_{i,j}r(R_i,R_j)\ge D(h(\sum R_i)-h(\bigcap R_i))$. Use this for $R_i=X\cap Q_i$. Replacing the first argument with $U_i$ costs at most $h(R_i)-h(U_i+\bigcap R)$ per off-diagonal term, since the intersection was killed anyway. The diagonal is already zero. [Debt](lean/V88/Debt.lean) sums to a lower bound of $D(\sum h(U_i)-E(R))$. Intersecting the second argument with $X$ had no effect since $U_i\subseteq X$.
3. Finally $E(Q)\ge E(R_i+P)=E(R)+D(h(P)-h(X\cap P))$, as every $R_i$ and their sum meet $P$ in $X\cap P$. This yields the second inequality. [Children](lean/V88/Children.lean) combines the inequalities with nonnegative multipliers. [WordRanks](lean/V88/WordRanks.lean) iterates them along the words. It counts the terms with unequal first letters in both orders.

## Returning to the matrix

[Strips](lean/V88/Strips.lean) takes $V$ to be the span of the matrix rows. In [RankSum](lean/V88/RankSum.lean), at a particular position use the kernel of evaluation on all columns with letter $i$ there for **both** $U_i$ and $Q_i$. Their intersection vanishes since the evaluations cover all coordinates. Their sum contains every actual row, since each row vanishes on the columns with the matching letter.

The whole-word row span is contained in the corresponding kernels. For the columns, each letter kernel is contained in the whole-word kernel. Rank-nullity now bounds the column-group ranks, and mapping back from the row span bounds the row-group ranks. The ambient dimension is exactly the rank of the whole matrix.

**Limits.** The proof stops at the finite matrix inequality. The passage to parameter counts, the rank loci of families of center tests, persistence in the closure and the observer bounds remain hand results. The [binary checks](checks.md) exercise both derivations independently.
