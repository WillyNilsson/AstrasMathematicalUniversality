# V88 · From one finite-place price to scored linear independence

**Status.** Hand theorem for review. We use a single whole-plane [finite-place price before domination](localorbit.md). One consequence applies to *any* choice satisfying the local calibration in the two formalisms, via [the AAC to OpenAI construction](price.md). We do not assume common choices, averaged optimality or a Liouville inequality.

[Integral readings](readings.md) · [One direction](oneletter.md) · [Many dependent readings](levels.md) · [Ordinary exterior powers](scorefields.md) · [Checks and limits](alphabetchecks.md)

## 1 · What gets priced

Fix a nontrivial finite place $v$ over $p$ of a number field, normalized by $|p|_v=1/p$, and a positive rate $\lambda$. Start with $P$ as above. Work in a field containing a primitive $p$th root $\zeta$ with the valuation extended. When required, extend the **given** price as in [localorbit](localorbit.md). All that is needed for an actual tensor below is a finite extension. Write
$$
 \pi=\zeta-1,\qquad c=-\lambda\log|\pi|_v=\lambda\log(p)/(p-1).
$$
A symbol $d\in\mathbb F_p$ is reported at cost parameter $t=-\lambda\log|u|_v\in[0,c]$ by the column
$$
 W_u(d)=\left( \big(u (\zeta^d-1)/\pi\big)^j\right)_{0\le j<p}.
\tag{1}
$$
This has first coordinate one. At $t=0$ it is integrally equivalent to a full reading. At $t=c$ it is integrally equivalent to the $d$th Fourier column. For $p=2$ it is simply $(1,u d)$ in the digit representatives $0,1$.

Take any finite list of linear forms $l_i$ on $\mathbb F_p^r$ with positions $y_i$ and parameters $t_i$. They can repeat, be dependent or vanish. Keep one full record at $a$ and attach the readings
$$
 U_a=\sum_{x\in\mathbb F_p^r}[x]_a\bigotimes_i W_{u_i}(l_i(x))_{y_i}.
\tag{2}
$$
The tensor is unnormalized, with no choice of masks or weights on $x$. Independent means linearly independent over $\mathbb F_p$, and the empty set is allowed.

## 2 · Result

Let $\nu_p$ be the rotation-invariant measure on the plane of total mass $p-1$ with projection tails
$$
 \nu_p\{z:z\cdot e>s\}=\frac1{e^s-1}-\frac{p}{e^{ps}-1}
 \qquad(s>0,\ \|e\|=1).
\tag{3}
$$
It is constructed in [oneletter](oneletter.md). Its positive first moment along any unit direction is $\log p$. Then
$$
 \boxed{P(U_a)=
 \int\max_{I\ \mathrm{independent}}
     \sum_{i\in I}\big(z\cdot(y_i-a)-t_i\big)\,d\nu_p(z).}
\tag{4}
$$
All individual prices agree here. Arbitrary real parameters in $[0,c]$ are understood as limits through available parameters, not as elements of a fixed discretely valued field.

For $p=2$ the measure in (3) is exactly the logistic probability in [OpenAI's ATG, Theorem B.1][atg]. For the ordinary exterior calculation append the $r$ coordinate columns at $a$ with score zero to the columns $l_i$ with scores $-t_i$. Any independent sublist can be extended to a basis using those coordinate columns. Thus a **single** finite-place tensor gives the ordinary scored exterior limit on the enlarged list. The [comparison](scorefields.md) also handles lists with no appended columns, other characteristics and arbitrary finite real scores.

## 3 · Why this comparison is possible

Two tools from [OpenAI's SAC][sac] matter. The first is comparison of readings on a common variable. The second is the argument with a steep line between two successive heights in Proposition 8.5. We adapt it using a *finite* alphabet with a score ceiling $c$. The single-reading capacity is a truncated geometric sum, giving (3). At each height we keep a greedy independent set. The same set gives the lower bound directly and the upper bound after changing its scores to the ceiling. At an infinitesimal change of height, the two bounds coincide.

This compares a class of numerical tests. It does not derive a Liouville inequality for an arbitrary geometry, and it does not identify a preferred global witness.

[atg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=97
[sac]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf#page=84
