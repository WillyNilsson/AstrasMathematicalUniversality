# V88 · The mean on every tensor determines the law, even with unknown widths

[Cycle criterion](cycle.md) · [Proof of the obstruction](cycleproof.md) · [Earlier moment method](readall.md)

## 1 · A general observation lemma

Work on a compact Hausdorff space $S$ of possible functions $q$ on nonzero integral placed tensors. In the application $q=P/\lambda$ at one place. Let $E$ be the set of real continuous functions on $S$ of the form $q\mapsto q(T)$. Suppose

* $E$ contains zero and a nonzero constant, is closed under addition, and separates the points of $S$.
* For every $a,b\in E$ there is $B\ge0$ such that at every positive integer $k$ there is $c_k\in E$ with
  $$
     0\le c_k-k\max(a,b)\le B
  \tag{67}
  $$
  pointwise on $S$.

Then
$$
     \left\{(a-b)/n:a,b\in E,\ n\in\mathbb N_{>0}\right\}
     \ \text{is uniformly dense in } C(S,\mathbb R).
\tag{68}
$$
In particular two regular Borel probabilities with the same means on $E$ are equal.

**Proof.** The displayed set is an additive group by clearing denominators. Its closure contains all real multiples of each element by rational approximation. By (67), $\max(a,b)$ belongs to the closure. Thus the positive part of $(a-b)/n$ belongs to it, by subtracting $b$ and scaling. Continuity of the positive part for uniform convergence gives the same conclusion for each element of the closure. Sums and differences now give both pairwise maxima and minima. Affine combinations of a separating coordinate and the nonzero constant interpolate arbitrary values at any two distinct points. For a repeated point a constant suffices. Apply the lattice Stone–Weierstrass theorem. Equal means extend to (68) by linearity, then to every continuous function by uniform convergence and finally to equal measures by regularity. [The Lean proof](lean/V88/CycleMeasure.lean) checks this argument abstractly.

## 2 · Why the local rules suffice

Use $q=P/\lambda$, even when the allowed rate varies within a compact positive interval. On a nontrivial finite place $v\mid p$ the one-entry tensor $p$ gives $-\log p$. At an infinite place use 2 to get $\log2$. A scalar one gives zero. Products realize sums. All coefficient-field evaluations are determined by integral ones, since one can clear denominators and use the divided scalar law. Take $S$ to consist of the resulting functions, identifying any equal divided functions for now. It is the continuous image of a compact set of allowed local data. One may use the closure in coordinate intervals when the same uniform bounds hold there.

For $a(q)=q(T)$ and $b(q)=q(Z)$ pad to the same support. Use $T^{\otimes k}\oplus Z^{\otimes k}$. Projection gives the lower bound in (67). The ordinary sum bound on the two zero-padded branches gives the upper bound at a finite place with $B=G\log2/\lambda_{\min}$, where $G$ is the support width. Even the maximum rule at zero width is allowed. At infinity use the normalized direct-sum width $G+\lambda/2$, giving $B=(G/\lambda_{\min}+1/2)\log2$. The support does not grow with $k$. The estimate needs no common exact direct-sum width on the finite samples. In particular it works for [unpinned prices](minorants.md).

At fixed rate we can multiply $q$ by the rate to recover $P$. For a varying rate, the identification so far concerns the law of $q$ only. The [scaling argument](cyclebase.md) separates the different global parameters using additional hypotheses. No scalar cutoff from a nontrivial valuation is available at a trivial absolute value. The proof of (68) itself would still apply if a nonzero constant observation were separately available.

## 3 · Why no moments are missing

The means in this statement include all **single-sample** tensor constructions. They determine much more than the means on a fixed list. For example, a scalar taking 0 or 2 equally often and a scalar constantly equal to 1 have the same mean. Their mean maxima against 1 differ. Equation (67) gives the latter test by a limit using the allowed operations. Applying the same argument to whole products accounts for joint values of an individual local rule on different inputs. Nothing in the observation space supplies the joint distribution of independent draws at different places.
