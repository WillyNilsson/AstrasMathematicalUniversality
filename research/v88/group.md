# V88 · The same differences can survive every shift

SHIFTS-088. A deterministic alternative for [the determinant construction, §2](linear.md). Hand proof for review. [Detector.lean](lean/V88/Detector.lean) checks the finite determinant test including the subgroup uniqueness implication. [group88.py](../../diagnostics/group88.py) builds the subgroups.

## Result

Let $G=(\mathbb Z/3)^n$, $D=\{1,2\}^n$. There is an additive subgroup $H$ and a single $R\subseteq D$ with
$$
 |H|>(3/2)^n/6,\qquad |R|>|D|/2,\qquad
 (d+R)\cap(b+D)=\varnothing\quad(d,b\in H,\ d\ne b).
$$
For $n=1$ the trivial group works. Below, for small $n$ we also use the trivial group whenever the target lower bound is less than one.

## Construction and proof

For $v\in G$ put $w(v)=|D\cap(D+v)|/|D|=2^{-|\{i:v_i\ne0\}|}$. A zero coordinate permits two choices and a nonzero coordinate permits just one. The mean weight on the group is $(2/3)^n$. Put $B(H)=\sum_{0\ne v\in H}w(v)$.

Start with $H=\{0\}$. While $3|H|\le(3/2)^n/2$, choose $g$ satisfying
$$
 \sum_{v\in H}w(v+g)\le |H|(2/3)^n.
$$
This is the average over all $g$. One can find such a $g$ from left to right. At each position try three digits and minimize the sum of prefix weights. All unchosen positions have a common conditional mean factor. This uses $O(n|H|)$ arithmetic operations per extension, with rational weights whose denominators divide $2^n$. It does not assert polynomial time in $n$.

The displayed upper bound is less than one, hence $g\notin H$. Adjoin $g$. The two new cosets have identical total weights by negation. Induction therefore gives
$$
 B(H)\le (|H|-1)(2/3)^n<1/2.
$$
The final group satisfies the desired size by the stopping condition. If no extension was allowed its weight sum is zero. Define
$$
 R=\{a\in D:(a+H)\cap D=\{a\}\}.
$$
The proportion removed is at most $B(H)$ by the union bound. If $d+a=b+a'$ with $a\in R$, $a'\in D$ and $b,d\in H$, then $a'=a+(d-b)$ forces $b=d$. This proves all assertions. For an upper bound $|H||R|\le3^n$ by disjointness. Thus $\log|H|/n\to\log(3/2)$.

## What changes in the price proof

Write $T_R$ for all pairs with difference in $R$ and both $n$-letter words at the center. For $b\in H$, the product determinant of [linear §2](linear.md) is supported on $b+D$ as a function of the difference. Filtering at the center to the union of the $d+R$ leaves exactly one nonzero entry among the rows at the helper. It is $\pm1$ and the center can correct that sign. These assertions also work in characteristic two.

The resulting tensor has a shared $H$-label $d$ between $0,z$ and an independent $T_R$ with the permutation $i\mapsto i+d$ on the first word, controlled by $d$. Relabel the word at the origin locally. Neither observer is initially given $d$. Apply the controlled permutation inequality of [V87, §2](../v87/latin.md) to obtain the lower bound
$$
 \|z\|\log|H|+P(T_R).
$$
For clarity, the extra copies in that inequality go to the observer positions multiplied by $\epsilon$, with the word legs moved from zero to final positions while the extra tags are fixed. At the intermediate time $\epsilon$ the observer can undo the shift. Convexity, followed by $\epsilon\downarrow0$, removes the tags. No permanent translation of the experiment is being charged to the output.

A common list of $n+1$ coordinatewise sign changes covers $D$ by images of $R$ (the expected number missed is below one). Select a sign change with a shared index on $0,x,y$. Each observer needs only this index to implement the covering permutation. At the center use the first covering preimage, discard duplicates and forget the index. Consequently
$$
 nP(T)\le P(T_R)+V(\{0,x,y\})\log(n+1).
$$
Combining and passing to rates proves (1) of [linear.md](linear.md) again. The common set separates the control of a translation from the subsequent covering argument.

## A limit to this method

All shifts of $D$ meet, since in each coordinate two subsets of size two in a three-element set intersect. In fact $|(a+D)\cap(b+D)|=2^{n-\mathrm{dist}_{\rm Ham}(a,b)}\ge1$. Thus a pair of shifts already precludes retaining every original difference under this uniqueness rule. Substantial overlap of the full sets and a common large *unique* subset are compatible.
