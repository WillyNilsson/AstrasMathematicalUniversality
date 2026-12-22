# V88 · Forcing an individual place class

[Finite recovery](lossgrid.md) · [Proof of the finite certificate](lossgridproof.md) · [Checks](lossgridchecks.md)

This result uses the same hypotheses as [the two-array test](tracegap.md). Here we **choose** a separating input. We can then prescribe a place class instead of accepting any orientation. The bound on perturbation size in [the box result](lossgridproof.md) is not asserted for this prescription.

## 1 · A finite-loss condition that forces a compatible extension

Put $d=|\Gamma|$. Choose $T$ of width $W>0$ with $h(T)>h(\sigma T)$ for $\sigma\notin J$ and with $\alpha=\sum_{j\in J}a_j(T)>d/(d+1)$. As in [the coverage proof](tracegapcover.md), take a fixed large power of a separating product. For $J=\Gamma$ use any nonzero integral tensor at positive width. Write $M=E(T)$.

Let $P$ be any member of the local family with $D_P(M)<\infty$. Say a place $z$ is compatible with $P$ if a local price $Q'$ at $z$ extends $P$ and satisfies $(Q')^\infty\le h$, equivalently $Q'\le h+\log N_z$ on **all** tensors. Then the compatible places are exactly one $J$-orbit. This conclusion requires no calibration hypothesis on the other inputs.

Indeed, choose an unrestricted local extension $Q$ at $w$ with $g=Q^\infty$. By (53) of [the matching proof](tracegapblock.md) choose $\rho$ so $g(\sigma T)=h(\rho\sigma T)$ for all $\sigma$. Set $g'=g\circ\rho^{-1}$. Then $g'(T)=h(T)$. For every $L$-input $Y$,
$$
      n h(T)+g'(Y)\le\max_{\tau\in\Gamma}\big(n h(\tau T)+h(\tau Y)\big).
$$
Use the ground inequality on traces of high powers of $T^nY$ as in (53). For fixed $Y$ the maximum on the right is eventually $n h(T)+h(Y)$ by strictness outside $J$. Thus $g'\le h$ everywhere, as in [the peak criterion](fieldorderproof.md). The extension $Q\circ\rho^{-1}$ gives the compatible place $\rho w$. Transport along $J$ gives all places in its orbit.

Conversely, for any compatible $z$, equality of the ordinary trace totals on $M$ and termwise domination give $(Q')^\infty(\sigma T)=h(\sigma T)$ for every $\sigma$. The response (55) on $M$ therefore uses the row
$$
          A^T_z(t)=\sum_{\sigma:\sigma^{-1}z=t}a_\sigma(T).
$$
For two places $z,t$ in one orbit $O$, at least the mass $\alpha/|O|$ contributes, since the weights on $J$ are constant. If they lie in different orbits at most $1-\alpha$ contributes. The positive gap
$$
                            \epsilon=\alpha/d-(1-\alpha)>0
$$
separates the two cases. Thus the scalar responses determine the compatible orbit uniquely. Denote it by $O(P)$. On any additional trace of finite loss the response must use this same orbit by the same termwise argument.

## 2 · Exactly how many local rules are required?

For each $t\in Z$ choose $b_t$ with scalar pattern $1_{Z\setminus\{t\}}$ in ground steps and put $M_{t,k}=E(b_t^k T)$. Then
$$
     D_P(M_{t,k})=D_P(M)+k\ell(1-A^T_z(t)),\qquad z\in O(P).
$$
Infinite baseline loss stays infinite. The slope is constant within each class. Its unique minimizing class is the orbit of $t$, with gap at least $\ell\epsilon$ to other classes. All classes are available at finite baseline loss by [coverage](tracegapcover.md).

Thus for large $k$ every optimizer on $M_{t,k}$ belongs to the prescribed class. It suffices that $k\ell\epsilon$ exceed the baseline loss of any available representative in that class. Such an optimizer realizes the least baseline loss within its class. Choose one such representative per class. These representatives compute the optimum on **every** $E(bT)$ with arbitrary nonnegative ground-step divisibilities over $v$, since the scalar increment is constant within each class.

Consequently the smallest number of members of the original family sufficient to compute all the optima on this catalogue by taking pointwise minima is
$$
                              \boxed{|J\backslash Z|.}                      \tag{58}
$$
Every class is necessary by its own forcing test, and one representative per class suffices. For all sufficiently large $k$,
$$
    D(M_{t,k}\otimes M_{u,k})=D(M_{t,k})+D(M_{u,k})
                   \quad\Longleftrightarrow\quad Jt=Ju.
$$
This follows by [the common optimizer test](frequencyjoint.md) and the shared least baseline cost within one class. For complete splitting (58) equals the number of ordinary extensions. It counts prices for this catalogue, with no conclusion that the same finite set computes every untagged value or supports an admissible law.

## 3 · Reading a specified response

For another nonzero integral $L$-tensor $Y$ on positive width and $u\in Z$, choose $c_u$ with pattern $1_{\{u\}}$. For each $t$ and all sufficiently large $k$,
$$
 D(M_{t,k}\otimes E(c_uY))-D(M_{t,k}\otimes E(Y))=\ell A^Y_t(u).                \tag{59}
$$
Use coverage on the two tensors $T,Y$ to obtain a price in the orbit of $t$ with both baseline losses finite. It suffices to take $k\ell\epsilon$ greater than their sum plus $\ell$. All optimizers on either product then lie in the same class. The increment is constant there, proving (59).

If just a fixed finite list of $Y$ is wanted, take the largest threshold in (59). The statement does not assert a uniform finite depth over arbitrary formats or heights. In contrast, [the certificate](lossgrid.md) gets a common orientation with a bound independent of those quantities.
