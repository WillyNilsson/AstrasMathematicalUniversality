# V88 · The same order of summation on signed abelian codes

[Square result](tolerance.md) · [Earlier denominator estimate](individual.md) · [Scope](tolerancechecks.md)

**Hand argument with additional inputs.** Here we assume the [boundary inequality and its hypotheses](boundaryprice.md) over a number field $K$. This is a separate route to the estimate. The rational square proof needs no such input. The point here is that many other targets and moduli work with the same choice of price.

## 1 · Statement

Use the notation of [individual §1](individual.md). Let $Y$ be supported on a subgroup $C$ of a product of finite abelian groups, with an arbitrary sign on each element of $C$. Let $w$ be the directional value there and $\Delta>0$ the width of the support of sites. Fix one modular flat $F$ over $K$, or more generally an ordinary flat dominating one homogeneous $H$ with the residual inequality of [boundary §1](boundaryprice.md). We use $H$ on all supports. For the modular case see that note for the cited selection results.

Suppose $Y=T+L+G$ over $K$ with $G$ entrywise in **any proper nonzero integral ideal** $\mathfrak a$. For $X=T,L,G$ and $v$ an infinite place put
$$
 u_{X,v}=\|X_v\|_F/\sqrt{|C|},\qquad
 p_X=\exp((F(X)-w)/\Delta)
$$
with weight zero for a zero array. Define $M_v(x)=\max_{|s|=e^x}\|L_v+sT_v\|_F/\sqrt{|C|}$ in complex coefficient space.

If $a$ is real and for each infinite $v$ there is some $x_v\le0$ with
$$
 M_v(x_v)< e^{a x_v},
$$
then at this **one** $F$,
$$
 e^{az}\le e^z p_T+p_L\qquad(z\ge0). \tag{9}
$$
In particular the simple sufficient condition $e^{x_v}u_{T,v}+u_{L,v}<e^{a x_v}$ works. For a general code $p_L$ may exceed 1. One may use $z$ with $az>\log p_L$ to force $T\ne0$ when $a>0$. If $L=0$, (9) gives $F(T)\ge w$ by taking $a\uparrow1$ at any fixed $z>0$. There is no requirement that $G$ vanish at infinity.

## 2 · Proof

First use distinct placements for the cyclic prime-power ports, with the reduction and digit reversals in [dualgrid §§2–4](dualgrid.md). There are $n=tR^r$ tiles with $t=R^3$, $r$ the number of ports. Apply the independent digit permutations and port signs of [tilebound §1](tilebound.md). The resulting ideal boundary $B$ has $H(B)\ge nw$, width $O(R)$, and external alphabet product and support size $\exp(O(n/R))$ for every choice. The squared-norm calculation there applies to any complex tile $X$ and gives
$$
 \mathbb E\|\mathcal N_\omega(X)\|_F^2
   = |\operatorname{supp}B| \big(\|X\|_F^2/|C|\big)^n .
$$

Suppose (9) fails for some $z\ge0$. Use the three sets in [the proof of (1)](toleranceproof.md). As there, choose $y_v,y'\le0$ first and then one $b>0$ so small that
$$
 e^{-a x_v-b y_v}\big(M_v(x_v)+e^{y_v}u_{G,v}\big)<1
 \quad\text{for all }v,\qquad
 \rho=e^{-az-by'}(e^zp_T+p_L+e^{y'}p_G)<1.
$$
Only finitely many places are involved here. If necessary increase the upper bound $\rho$ to make it positive and still less than 1.

* Fixing the set of $G$ positions first gives the High sum $V$ in $\mathfrak j_n=\mathfrak a^{\lceil bn\rceil}$, since the other positions sum to $Y-G$ and the checks are integral. Thus the parameters of [boundary §2](boundaryprice.md) are $g=b\log N\mathfrak a/[K:\mathbb Q]>0,\ g_-=0$.
* For Few, apply the two-circle extraction of [§4](toleranceproof.md) to $\mathcal N_\omega(L_v+sT_v+hG_v)$ at each $v$, replacing the prefactor $Q$ by $|\operatorname{supp} B|^{1/2}$. The root mean squared error decays exponentially at every $v$. By summing the squares normalized by their positive upper bounds squared, choose one realization with at most an extra factor $\sqrt{\#\{v\mid\infty\}}$ in each norm. The external alphabet bound gives exponential decay also in absolute sum.
* All three sums have absolute sums at most $\exp(O(n))$ at infinity by fixed tiles and $O(n)$ checks. Thus for the Many sum $A$, the boundary estimate yields $nw\le H(B)\le H(A)+o(n)$ and $A\ne0$ eventually.

Group the Many words by letter counts at each center as in [tilebound §4](tilebound.md). In the upper bound use $H(X)\le F(X)$ for each nonzero letter. The product of multinomial counts times powers of $p_X$ for a fixed class is at most the entire Many mass $P(\mathrm{Many},p)\le\rho^n$. The local sums therefore cost at most $nw+n\Delta\log\rho$. The final addition on the exterior costs at most $O(R^{r+1}\log(t+1))=o(n)$. This contradicts the preceding lower bound. Passing to limits of distinct placements is valid by [dualgrid §4](dualgrid.md), continuity of prices by wire movement and the unchanged strict norm hypotheses.

The earlier [denominator bound](individual.md) instead sums away part of the divisible error when controlling norms. It can be useful with large real size. Here we pay for real size and the ideal can be fixed. Both conclusions use the same $F$ if the two sets of assumptions hold.
