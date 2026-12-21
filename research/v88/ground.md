# V88 · Changing the number field while preserving a chosen price

**Status.** [The Lean comparison](lean/README.md) uses the AAC relation, functional, minimality, homogeneity and Liouville predicates themselves. Here is the mathematical argument. No conjectural statement about elliptic curves or $L$-functions is an input.

## 1 · What is fixed

For a number field extension $K\hookrightarrow L$ write $O_K,O_L$ for the rings of integers with their global AAC structures. The absolute value in a form test is trivial. On an integer $x$ the seminorm used to charge its size is the **house**, the maximum modulus of the complex embeddings of $x$. A form's mass is the sum of those sizes. Apply $\iota$ to every entry of an array, leaving its sites and log budget unchanged.

For all sets of tested bounds $C,D$ and every $\delta\ge0$, [Trace.asymptotic](lean/V88/Ground.lean) gives
$$
\iota C\preccurlyeq_\delta \iota D
\quad\Longleftrightarrow\quad
C\preccurlyeq_\delta D .
$$
Here the notation means [AAC `IsAsympRestriction`][rel]. In particular the usual singleton comparisons at $\delta=0$ agree. On any nonempty site type, **each** functional $F$ over $O_K$ is the restriction of some functional $G$ over $O_L$. All its old values are kept at once.

## 2 · Why the cost does not grow with the number of copies

Choose a $\mathbb Z$-basis $(u_i)$ of $O_L$. For $\phi$ a row over $O_L$ apply $T_i(a)=\operatorname{Tr}_{L/K}(u_i a)$ entrywise. Each new row lies over $O_K$, and for any constant array $X$ over $O_K$
$$
(T_i\phi)X=T_i(\phi\,\iota X),\qquad
\operatorname{mass}(T_i\phi)\le [L:K]\,\|u_i\|\,\operatorname{mass}(\phi).
$$
This uses the sum over embeddings for trace, the maximum over embeddings for house and integrality of relative trace. If $\phi\,\iota X\ne0$, one of the new rows still detects $X$. Otherwise the nonzero element would be orthogonal to the entire $\mathbb Q$-span of the $u_i$ for the nondegenerate relative trace form. Every row still kills all old arrays killed by the original row. See [Trace](lean/V88/Trace.lean).

Take $c\ge0$ with $e^c\ge[L:K]\max_i\|u_i\|$. In [the finite hull test](lean/V88/House.lean) a form of log mass at most $b$ thus descends with budget $b+c$. The implication on individual vanishing tests is enough since the global absolute value is trivial. The allowed list of images remains unchanged. Images commute with changing rings because the same merges and zero-one maps are available in either. For the forward passage from $K$ to $L$ a hull at slope $\eta\ge0$ and loss $e$ therefore needs loss at most $e+\eta c$. The reverse passage uses the original row embedded in $O_L$ with no extra charge. Pull back the finite list of alternatives once.

At asymptotic slope $\delta$ and accuracy $\epsilon>0$, the extra $(\delta+\epsilon)c$ is paid once in the additive constant. It does **not** enter the coefficient of the tensor power $k$. This order of quantifiers is crucial. A trace projection applied to each factor separately would not give this proof.

## 3 · Why the entire price can be prescribed

[Change.extend](lean/V88/Extend.lean) works for any change of rings preserving and reflecting singleton comparisons against arbitrary sets of alternatives. Give the larger ring all the transported bounds of $F$. For every binary wire from a fixed site this includes a finite bound. The [AAC wire lemma][wire] implies finiteness of the implied bounds on the larger ring. Reflection implies that no transported tensor is forced below its $F$-value. [AAC duality][dual] extends $F$ with equality everywhere on the original ring. Preservation lets us restrict any $G$ back.

The same argument also operates with the **zero** seminorm and a nontrivial absolute value. There [the required reflection and preservation](finite.md) follow from weighted elimination. Confusing the two seminorms would lose the mass restriction in the global proof.

## 4 · Keeping minimality

Assume now that $F$ is geodesic on the AAC plane and minimal among all functionals with its given distances. Extend it to $E$ as above. The space of functionals with those distances is compact by [the argument used in AAC][compact]. Take a minimal $G\le E$ in this space. Restrict it to $K$. Its distances are still those of $F$ since the binary wires come from $K$. It is at most $F$, so minimality of $F$ forces equality. The old geodesic norm may be used verbatim.

[Tower.extend](lean/V88/Tower.lean) includes homogeneity and the AAC Liouville bound for this minimal extension by the original [homogeneity][compact] and [Liouville][minimal] theorems. Iterating this gives compatible values on an increasing sequence of number fields. This argument alone gives neither uniqueness on new entries nor compatibility of separate probability laws attached to those fields. It does not show that an arbitrary restriction of a minimal price stays minimal.

**Control.** Using only the plain trace in §2 fails already over $\mathbb Q(i)/\mathbb Q$. The row $(i)$ detects $(1)$ but its trace is zero. Multiplying by $i$ first gives trace $-2$.

[rel]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/AsymptoticRestriction.lean#L86-L108
[wire]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Duality.lean#L59-L76
[dual]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Duality.lean#L246-L268
[compact]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/NormedPlane/Minimal.lean#L39-L84
[minimal]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/Main.lean#L70-L136
