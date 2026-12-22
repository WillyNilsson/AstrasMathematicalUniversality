# V88 · Binary square proof map and checks

**Read first.** [The general result](binarydual.md) gives three bits on every binary lift of the crossing wires. [The geometric lemmas](transverse.md) explain the two terms in the bound. [The binary-form calculation](fusion.md) gives a second explicit family for $W'_2$. The full theorem is a hand proof for review. The [Lean audit](lean/Audit88.lean) checks components in the separate V88 build.

## 1 · What is formalized

The index $m$ in the array $F(m,n)$ below is the number of vertical binary factors before identifying adjacent unlike letters. The radius is $R=n+1$. Here we use **natural logs** with $w=2R$, $\delta=\sqrt{R^2+1}-R$, $L=\ln q$. The entries of $F$ are ordinary log prices of $S_m$, and $G(m,n)$ is the price of $S_{m+1}\star T_{m+2}$. These indexing conventions account for a shift of one in the two blocks.

* [DualBlocks](lean/V88/DualBlocks.lean) iterates the **adjugate** and block transpose. The adjugate version of [binarydual (3)](binarydual.md) has the extra scalar $\det\mathbf T_r$. The reduction lemma works for an arbitrary ring homomorphism and nonsingularity when the target ring is nonzero. On integral inputs with identity residue the nonzero scalar has no effect on a preflat. Over a field the whole sequence agrees up to nonzero scalars with the inverse version, by induction. For rational denominators prime to $p$, the inverse argument is directly over the local ring.
* [WordQuotient](lean/V88/WordQuotient.lean) checks the finite-degree kernel, surjectivity and injection in the binary quotient model. Identify $[k]$ with $X^k$. The quotient map is $(f_0,f_1)\mapsto f_0+Xf_1$ and the kernel map is $g\mapsto(-Xg,g)$.
* [BinaryForms](lean/V88/BinaryForms.lean), [Degrees](lean/V88/Degrees.lean) and [Intertwine](lean/V88/Intertwine.lean) verify the polynomial identities of the alternative proof, in the chart $x_0=1$, $X=x_1/x_0$. The row acts by $m-X\partial_X$ or $\partial_X$. The multiplication and skew maps split the gradient and curl up to the factor $m+1$.
* [Concave](lean/V88/Concave.lean) proves monotonicity of the weighted residual and rigidity at the lower endpoint. [FarTerminals](lean/V88/FarTerminals.lean) checks the limit and allows a different finite error coefficient in each degree. [BlockSum](lean/V88/BlockSum.lean) proves the weighted estimate from word counts by the binomial theorem without Stirling. [SquareTest](lean/V88/SquareTest.lean) assembles the estimates in `V88.Fusion.crossing_bound`.

## 2 · Inputs to the last Lean theorem

1. $F(0,n)=2L$ from the horizontal identity wire.
2. $F(m,n)-w\ln(m+1)$ decreases in $n$ by the two movement wires.
3. $F(m,n)\ge w\ln(m+1)-2L\delta$ by the full matrix cut.
4. $G(m,n)\le F(m+1,n)+(w+2\delta)\ln2$ by attaching the two binary wires at the horizontal endpoint.
5. For all $r,k$ with $0\le k\le r$,
$$
 kF(m,n)+(r-k)F(m+2,n)+w\ln\binom rk
 \ \le\ r(G(m,n)+4\delta\ln2).
$$
This is the type restriction of [transverse §3](transverse.md) with the weaker two-wire copying cost, using $\ln\binom rk\le r\ln2$. The case $r=0$ is scalar.

The conclusion is $F(1,n)\ge w\ln2+L$. The parameters are continuous in the hand argument. The integer radii suffice at the square. Connecting the matrix identities to operations on the original preflat, including the change of basis, induced quotient maps, degeneration, label copying and tensor powers, is **by hand**. The build does not assert an end-to-end Lean theorem for Eto's preflats.

## 3 · Independent exact checks

From the repository root run

```sh
python3 -B diagnostics/fusion88.py --all-pairs
```

The 65,658 cases comprise

* 65,536 one-step tests $\mathbf T=I+2A$ for all zero-one four-by-four matrices $A$,
* 120 longer chains with horizontal alphabet two or three and prime 2, 3 or 5, including the two simultaneous subquotient formulas,
* the $W_2$ sign and exchange identities followed by a six-step chain, and
* the swap control. Its full matrix is invertible but its next matrix has rank one, so testing invertibility just at the start is insufficient for this construction.

The script uses integral cofactors and actual matrix entries. It tests no numerical tensor prices. The theoretical statement covers infinitely many lifts. All negative controls here concern hypotheses or methods, not a counterexample to the square conjecture.
