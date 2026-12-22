# V88 · Testing uniqueness of extension by two complementary arrays

[Matching and the local blocks](tracegapblock.md) · [Why all choices occur](tracegapcover.md) · [Checks and limits](tracegapchecks.md)

**Hand theorem for review.** Two arrays over the original number field have the same ordinary geometric cost. Each individual local rule charges a fixed total extra loss on them. Minimizing separately can reduce the total. At a completely split prime, the existence of **any** strict reduction in these tests is equivalent to nonuniqueness of the ordinary geometry over the larger field. We have no example realizing the nonunique alternative.

## 1 · One prime, one bound

Let $L/K$ be finite Galois, $\Gamma=\operatorname{Gal}(L/K)$. Fix a nontrivial finite place $v$ of $K$, write $Z=\{z:z\mid v\}$ and use absolute values extending that of $K_v$ as in [individual extension](localorbit.md). Put $\ell=-\log|\pi|_v>0$ for an integral uniformizer of $K$ at $v$ and $n_v=[K_v:\mathbb Q_p]/[K:\mathbb Q]$. Use natural logs.

Let $H$ be a homogeneous ordinary plane geometry on $K$, $h$ an ordinary homogeneous extension to $L$, and $J=\{j:h\circ j=h\}$. All such extensions are conjugate by [the ordinary trace argument](fieldorderproof.md). The geometry uses the trivial absolute value. Local prices below use the **nontrivial** place $v$ at rate one.

Take any nonempty compact family of whole-plane local prices $P\le H+\log N_v$ on $K$, with the [first-order losses](frequency.md)
$$
 D_P(X)=\lim_{r\to\infty}\big(rH(X;y)-P(X;ry)\big),\qquad D(X)=\min_P D_P(X)
$$
on nonzero integral placed arrays. Assume only the single-place bound
$$
                  n_v D(X)\le A_K(X)\quad\text{for all such }X.                 \tag{49}
$$
Here $A_K$ is the average with local-degree weights of log absolute sums at the infinite places. The Frobenius version suffices. For example, take the support of a [given admissible law](fieldlaws.md) at $v$ or the full dominated family when such laws exist. Apply the estimate at increasing radii and use monotone convergence, after rescaling to rate one. We will not assume a choice of laws or a bound involving multiple places in proving the result from (49).

## 2 · Two inputs seen downstairs

Choose a $K$-basis $(e_j)$ of $L$ consisting of algebraic integers and generating the full integer lattice after localization at $v$. Such a basis exists by freeness over the localized discrete valuation ring and clearing denominators prime to $v$. For a nonzero integral $L$-tensor $C$ on a fixed finite set $S$ of width $W>0$, write
$$
 E(C)_{(i_x,j_x)_{x\in S}}
 =\operatorname{Tr}_{L/K}\!\left(C_{(i_x)}\prod_{x\in S}e_{j_x}\right).
$$
Use one additional index at each site to index this basis, including on an entire powered tensor. For $U\subseteq Z$, choose $b,c\in O_L\setminus\{0\}$ with
$$
 -\log|b|_t=\ell\,1_U(t),\qquad -\log|c|_t=\ell\,1_{Z\setminus U}(t)
 \quad(t\in Z).
$$
Use the Chinese remainder theorem with exact valuations $0$ or $e(t/v)$, allowing any behavior elsewhere. In particular these are steps of the **ground** uniformizer, even in ramified extensions. For integers $k\ge 0$ put
$$
 X=E(C),\quad X_k=E(b^k C),\quad Y_k=E(c^k C),\quad
 G_k=D(X_k\otimes Y_k)-D(X_k)-D(Y_k).
$$
All three single arrays have ordinary cost $H(X)$ by the invertible trace maps and ordinary scalar invariance. Define
$$
 a_\sigma(C)=\frac{\exp(h(\sigma C)/W)}{\sum_\tau\exp(h(\tau C)/W)},\quad
 s_z(C,U)=\sum_\sigma a_\sigma(C)1_U(\sigma^{-1}z),\quad
 s_-=\min_z s_z,\quad s_+=\max_z s_z .
$$

## 3 · Result

For every $k$,
$$
 \boxed{D(X_k\otimes Y_k)=2D(X)+k\ell,\qquad
                  0\le G_k\le k\ell(s_+-s_-).}                              \tag{50}
$$
Moreover **eventually** $G_k$ is affine of slope $\ell(s_+-s_-)$, including the case of ties. Thus
$$
 \boxed{\lim_{k\to\infty}G_k/(k\ell)=s_+-s_-.}                              \tag{51}
$$
For the direct sum in place of the product the excess over the mean of the separate optima equals $G_k/2$, by [the expression formula](frequency.md) and equality of the ordinary costs.

Taking the supremum of (51) over all $C,U$ gives **zero** if $J$ is transitive on $Z$, and **one** otherwise. In the first case every $G_k$ vanishes. In the second, a finite pair already has $G_k>0$, ruling out one simultaneous optimizer even on this pair. Here one is a supremum over inputs. All the weights for a fixed input are positive.

At a completely split $v$ the action of $\Gamma$ on $Z$ is free and transitive. For a singleton $U$ the values $s_z$ just list the $a_\sigma$. Thus $G_k=0$ for all these tests iff $h$ is invariant under $\Gamma$, equivalently iff **$H$ extends uniquely to $L$**. One nontrivial prime suffices if it splits completely and (49) holds there. At a nonsplit place the conclusion is precisely the test of transitivity. For a single place upstairs all tests vanish automatically.

Consequently, if (49) and product additivity of $D$ hold outside a finite set of places, $H$ extends uniquely through every finite Galois field, hence to algebraic coefficients given ordinary existence. Use [the elementary split-prime argument](orbitmass.md) separately for each field. No converse to this last assertion about full additivity is established.
