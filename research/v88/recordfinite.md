# V88 · The same full-record test on the AAC and ERH sides

[Main theorem](record.md) · [Error calculation](recordproof.md) · [Ground tests in Lean](groundtests.md) · [Prior hand comparison](bidirectional.md)

## 1 · What is actually needed at a finite place

Fix a homogeneous geometric log functional $H$ and one common $\lambda>0$. At each finite place let $Q_v$ on nonzero ground-field tensors have the scalar shift $\lambda\log |a|_v$, projection lower bound, ordinary soft sum bound of width $G$ on a common format, monotonicity under integral point maps and
$$
 Q_v(T)\le H(T)+\lambda\log\|T\|_v.
$$
For the argument it suffices to have the two-block inequality [recordproof (1)](recordproof.md) at finite places and the displayed upper bound, scalar rule and projection. These hypotheses hold for a single dominated price, the [unlabelled regularization](minorants.md) $p_{v,\lambda}$, and the [whole-plane supremum](anchors.md) $B_{v,\lambda}$ when the normalized local family is nonempty. The upper bound for a stack follows by padding the two blocks with zero and adding. The unlabelled regularization is allowed to give a value **below** $u$ on $U$.

One can also take an expectation of individual local prices. An expectation need not obey a soft upper bound on the means. In that case apply the proof to each sample with a uniform error and **then** average. A pointwise supremum over a fixed nonempty family works by taking suprema in the same inequalities. Choosing unrelated families afresh on the two arguments would not suffice.

Choose a height $h_\infty$ given by the weighted sum of logs of the entrywise absolute-sum norms or of the Euclidean norms at infinity. On integral inputs consider the margin in log-price units
$$
 A^Q(T)=\lambda h_\infty(T)+\sum_{v\text{ finite}}n_v(Q_v(T)-H(T)).
$$
The sum can be $-\infty$. The criterion concerns **all** placements. No law at infinity is assumed. The proof on integral inputs also works for the log sum of the houses of the entries with the same rational integer scalings.

## 2 · Identical tests, different normalization

With the **same arrays** $Y_m$ of [record](record.md) use only the finite places over $D_m$ and compute
$$
 L^Q_m(T)=\lambda h_\infty(Y_m)+
 \sum_{v\mid D_m} n_v(Q_v(Y_m)-u)-\lambda(m+1)\log C_m.
$$
Then
$$
 \boxed{A^Q(T)=\inf_{m\ge1}\big(L_m^Q(T)+m\delta(T)\big)
              =\lim_{m\to\infty}\big(L_m^Q(T)+m\delta(T)\big).}
\tag{1}
$$
In particular validity at $T$ is equivalent to
$$
 H(T)=u+\inf_{m\ge1} L_m^Q(T)/m .
\tag{2}
$$
There are $m$ copies of $\delta$ in this test and $m+1$ in the full adelic one. The separate height at infinity makes no subtraction of $H$.

Indeed the finite-place argument of [recordproof §3](recordproof.md) is unchanged, using only $Q_v(U)\le u$. At every infinite place the log norm of the stack minus $k\log C_m$ lies between $\log\|T\|$ and
$$
 \log\|T\|+\frac{\|U\|}{\|T\|}\,2^{-k}.
$$
This follows by projection and the triangle inequality, and also holds for the sum of houses. Only finitely many infinite places occur. Thus $L_m^Q+m\delta$ is the partial margin plus a nonnegative error tending to zero. Now use monotonicity of the partial margins as before. In the pinned case $Q_v(Y_m)=u$ outside the indicated finite set at all finite places, so one could have measured the full margin of $Y_m$ directly. Restricting the sum is essential to cover unpinned scores without assuming that equality.

## 3 · What the test says about the two sources

* In [the unpinned arithmetic comparison](bidirectional.md), take $Q_v=p_{v,\lambda}$ and the absolute-sum height. The equivalence with AAC's full `ObeysLiouville` uses the hypotheses and hand reductions there, including identification of the regularization. Here (2) gives an equivalent way to test exactly that numerical estimate.
* For $Q_v=B_{v,\lambda}$ and the Euclidean height one gets the product test of [ERH §4.2](comparison.md) for the corresponding prescribed geometry, **assuming the required local families exist**. For a common family of given finite laws use the expectation version and compare the two different heights as in [numberlaws](numberlaws.md).
* In a complete comparison, real and complex places are priced too. Then [record (4)](record.md) applies with its own normalization and the same two blocks.

These equivalences do not identify $p$ and $B$ as functions. They do show that a pointwise discrepancy cannot hide from the full-record inputs. At one finite $v$ over $p$, for **any** of these scores,
$$
 Q_v(T)=\lim_{j\to\infty} Q_v([p^j U;T]).
$$
Projection and the same soft bound prove this directly. In fact for the prescribed $Y_m$ at this $v$, $Q_v(Y_m)$ tends to $Q_v(T)$ since $C_m$ is a unit there eventually. The argument identifies evaluations on a smaller test class. It does not convert an independently optimized value into a single coherent choice.
