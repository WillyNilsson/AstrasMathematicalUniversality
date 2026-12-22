# V88 · From one test per rule to one rule for every test

[Field question](fieldorder.md) · [Proof of the trace criterion](fieldorderproof.md) · [Checks](fieldorderchecks.md)

## 1 · A compact choice lemma

Let $\mathcal X$ be any nonempty collection of tests. Let $f(x)\ge0$ be a budget and $g_i(x)$ real readings for $i$ in a compact space $I$. Assume $i\mapsto g_i(x)$ continuous for each $x$. Suppose for each $x,y$ there is some finite $C$ such that for any nonnegative integers $n,m$ there is a test $z$ with
$$
 f(z)\le\max(n f(x),m f(y))+C,\qquad
 g_i(z)\ge\max(n g_i(x),m g_i(y))\quad(i\in I).
$$
Then
$$
 \boxed{(\forall x\ \exists i,\ g_i(x)\le f(x))
   \quad\Longleftrightarrow\quad
   (\exists i\ \forall x,\ g_i(x)\le f(x)).} \tag{21}
$$

**Proof.** Suppose each $i$ fails some test. The open sets $\{i:g_i(x)>a\}$ for $f(x)<a$ cover $I$. Pass to finitely many. Each has a failure with a strict margin, uniform on that set. To join two such sets with tests $x,y$ and thresholds $a,b$, choose $n=\lceil T/a\rceil$, $m=\lceil T/b\rceil$ for $T$ large. Then $nf(x)+C,mf(y)+C<T$ since both ratios are strictly below 1. The resulting $z$ has $f(z)<T$ and $g_i(z)\ge T$ throughout the union. Repeat this finite operation. The final test fails for every $i$. Empty $I$ also gives the equivalence. The reverse implication is immediate.

The conclusion requires no convex mixtures, no common optimizer for the pointwise minima, and no assertion that their lower envelope is itself a price. The ability to combine failures is essential. For a test set of only two elements, with budget one and readings $(0,2)$ and $(2,0)$, the left condition holds and the right one fails. There is no combined test.

## 2 · Three applications

Use nonzero placed tensors, with any number of extra one-letter sites. For $f=sF$ with $F$ ordinary, $s\ge0$, and $g_i$ ordinary, take the direct sum of the two indicated powers over the union of the supports. The overhead is $sW\log 2$ for the width $W$ of the union. Each summand is a restriction. If needed, adjoin two distinct dummy sites before adding. This proves the hypothesis at arbitrary placements.

1. For a compact family $\mathcal A$ of flats, one member below $F$ exists exactly when every test has a possibly different member below $F$ on that test. For modular flats over a number field this gives another equivalent condition in [ascent](ascent.md), taking the closed family of all modular flats. For a family specified by arithmetic laws, compactness of the chosen projection must first be justified.
2. Apply the lemma to any **closed subfamily**. For example restrict modular choices by $G(Y)\ge b$. A single modular $G\le F$ retaining that threshold exists exactly when for each $X$ some modular $G_X$ simultaneously satisfies $G_X(Y)\ge b$ and $G_X(X)\le F(X)$. Arbitrary closed additional constraints work. This complements the [supply formula](lowermarks.md).
3. Suppose $L/K$ is not normal. Fix an extension $f$ of the upper rule to $L$. For $X$ over $L$, take a normal closure $P/K$. Compute $m_H(X)$ by (20) in [the proof](fieldorderproof.md) on $P/K$. This is precisely the minimum over extensions of $H$ to $L$, since each such extension extends further to $P$. The class of restrictions is finite. Thus $m_H(X)\le s f(X)$ on all $L$-tensors is necessary and sufficient for an extension dominated by $s f$ on $L$. The right side here uses the specified $f$.

The pointwise condition in (21) uses a **minimum**. Replacing it by a statement about one supremum on each test would answer a different question.
