# V88 · From comparisons of optimized margins to prescribed finite-place tests

[Proof](orderproof.md) · [Which choices can be identified?](orderhull.md) · [Lean and independent checks](orderchecks.md) · [Constant contribution at infinity](tight.md)

**Hand theorem with partial Lean checks.** Assume one number field, one positive common rate and a compact collection of allowed choices containing a normalized choice. Suppose we can ask, for certain pairs of arrays, **which has the larger optimized arithmetic margin?** The optimizer may change between sides and questions. Then we can recover the rate and the best total for any finite list of local observations with nonnegative weights. We can keep the restrictions on which choices may occur together.

These questions are stronger than asking whether each margin is nonnegative. They are weaker in the data requested than reading numerical margins. The distinction between separately optimizing each side and comparing two sides under the very same choice will be important.

## 1 · Allowed families and observations

Use a nonempty compact family $\mathcal C$ of tuples of Radon probabilities on the [unpinned additive prices](minorants.md) at the finite places of $K$, with product weak topology. First think of a fixed homogeneous geometry $H$ and positive rate $\lambda$. Write $n_v=[K_v:\mathbb Q_p]/[K:\mathbb Q]$ at $v\mid p$, with $|p|_v=1/p$. Write $\mathcal C^0$ for the nonempty closed subfamily supported on whole-plane normalized prices at **every** prime. This is the two-axis condition of [anchors](anchors.md). A singleton of normalized laws is allowed. At the opposite extreme take all independent local choices under $H$ when normalized choices exist. For a full adelic family take its projection onto the finite laws. Retain all correlations between the permitted choices of laws, without specifying a coupling of samples at distinct primes.

For integral $Z$ let
$$
 \Phi(Z)=\min_{\mu\in\mathcal C}\sum_{v\ {\rm finite}} n_v
          \left(H(Z)-\int P(Z)\,d\mu_v\right).
$$
The summands are nonnegative. The minimum exists as an extended value by lower semicontinuity. All arrays queried below have finite minima because a normalized tuple has only finitely many nonzero terms on them.

For a pair $X,Y$ in a common row frame as in [the scalar Gram theorem](tight.md), use its integral presentations $\widehat X,\widehat Y$. We ask for the bit
$$
   \max_{C} A_C(\widehat X)\ \ge\ \max_C A_C(\widehat Y).
\tag{54}
$$
In the absolute-sum or Frobenius formulation subtract the finite loss of a tuple from the corresponding fixed budget on each array. In the full ADL formulation use the whole margin for each admissible comparison, with the finite projection above. All our frames are products and direct sums of wires. Thus in each formulation (54) says exactly $\Phi(X)\le\Phi(Y)$. The proof uses the constant infinite contributions (51)–(52). It does not presume identical admissible families in different formulations. For unrestricted independent choices the optimized finite values are the tight unpinned AAC readings of [the ground comparison](bidirectional.md), subject to its hypotheses.

The result also works if a compact family carries different geometries $H_C$ at the same rate. Use continuous dependence of the chosen global and expected local coordinates, the same integral bounds and the same normalization criterion. Every $H$ used on the measured arrays is a fixed frame value. The arithmetic feasibility consequence with a prescribed geometry in [the next note](orderhull.md) keeps that geometry fixed.

## 2 · Two matrices determine the rate

Let $p$ be any rational prime, put $a=\lambda\log p$ and let $g>0$ be a two-site distance. Write
$$
 d_a(g)=g\log\frac{2}{1+e^{-a/g}} .
$$
For $\operatorname{diag}(1,p)$ the optimized finite loss is $d_a(g)$. Indeed at each $v\mid p$ the two diagonal entries and the ordinary sum inequality at width $g$ upper-bound every unpinned reading by $g\log(1+e^{-a/g})$. A normalized tuple attains this everywhere by the two-site direct sum. All other places have zero optimum loss. This also proves the same statement for $p^m$ with $ma$.

Use the common identity frame for
$$
       X=\operatorname{diag}(1,p^3),\qquad Y=pI_2 .
$$
The bit (54) is yes precisely when
$$
 d_{3a}(g)\le a
 \quad\Longleftrightarrow\quad
 g\log\varphi\le a,\qquad
 \varphi=(1+\sqrt5)/2.
\tag{55}
$$
Indeed $z=e^{a/g}>1$ gives $2/(1+z^{-3})\le z$, or $(z-1)(z^2-z-1)\ge0$. This recovers $\lambda$ by rational spacings alone, including over split and ramified primes. The matrices shown are the **coefficient inputs** to (51), which adds rows. No absolute measurement or assumption that the rate is rational is needed.

## 3 · The number recovered from order

Choose any finite nonempty list $\Pi=((v_i,T_i))_i$ of finite places and nonzero integral placed tensors. Repetitions are allowed. Add a dummy distinguished point $o$ common to all. It may be chosen distinct from the original sites. Use the other indices as columns, preserving their original positions. Let $U_i$ be the identity record from those indices to $o$. Its known log value is $u_i=\sum_j |o-y_{ij}|\log m_{ij}$ for the column leg dimensions $m_{ij}$ at $y_{ij}$. Put $U=\bigotimes_i U_i$ and $u=\sum_i u_i$. Write
$$
 L_{\mathcal C}(\Pi)=\min_{\mu\in\mathcal C^0}
     \sum_i n_{v_i}\left(u_i-\int P(T_i)\,d\mu_{v_i}\right).
\tag{56}
$$
**Claim.** Questions (54) determine (56). The upper reference is $u_i$, common to all geometries. Arbitrary nonnegative rational weights follow by repetitions and rescaling. No assumption that $T_i$ is primitive or that a prime ideal is principal is needed.

### Arrays for the questions

At step $n\ge1$ choose $E_{i,n}$ to be a column of integral generators of $\mathfrak p_{v_i}^{\,n}$. An integer basis of that ideal has $[K:\mathbb Q]$ entries and suffices. Use vertical stacks at $o$ and set
$$
    X_n=\bigotimes_i [T_i; E_{i,n}U_i] .
$$
Here a column multiplying an array means a stack of its multiples. Let $J$ be the distinct **rational** primes below the list. Choose
$$
  e_{p,n}=\min\{j\in\mathbb N:p^j\ge n^n\},\qquad
  s_n=\prod_{p\in J}p^{e_{p,n}} .
$$
In contrast to [the numerical construction](allprimes.md) this integer needs **neither the rate nor any additional primes**. Use $W_{n,1},W_{n,2}$ from [the two binary summands](binaryread.md) at radius $n$. Define
$$
 Y_n(V)=(s_n V)\oplus W_{n,1}\oplus W_{n,2},\qquad
 b_n=2\sqrt2\,n,\quad h_n=2n\log2 .
$$
Use the union of input and wire sites for the sum, padding by one-dimensional legs. Start with any $N$ such that for $n\ge N$ all original sites including $o$ are interior to the wire diamond and $u\le h_n$. Thus the width is $b_n$. Define the known scale
$$
      K_n=1+2\exp((h_n+\lambda n\log n-u)/b_n).
\tag{57}
$$
In particular $K_n\to\infty$ at every positive rate.

Fix any rational prime $\ell$, for instance 2. At distance $g>0$ from $o$ use a fresh leg and the two-site factors $I_g=I_2$ and $D_g=\operatorname{diag}(1,\ell)$. One can avoid coincident sites by the direction of that leg. The factors multiply **after** the direct sums. Use (54) on
$$
     X=Y_n(X_n)\otimes I_g,\qquad
     Y=Y_n(U)\otimes D_g .
\tag{58}
$$
A common frame is $(U\oplus W_{n,1}\oplus W_{n,2})\otimes I_g$. At $o$ the two wires have one row each, on disjoint branch coordinates. The record branch has full column rank on its own coordinates. Each coefficient matrix has full rank on the frame, as required in (51). The arrays after the common presentation have dimensions independent of $n,g$ for a fixed list and field. Their entries and positions vary.

### Exact criterion

For any real $B\ge0$,
$$
 \boxed{L_{\mathcal C}(\Pi)\le B\ \Longleftrightarrow\
 \text{(54) holds on (58) for every } n\ge N,\ g\in\mathbb Q_{>0}
 \text{ with } B<K_n d_{\lambda\log\ell}(g).}
\tag{59}
$$
In particular a false bound has a **finite comparison** witnessing failure. There is no asserted computable upper bound on when it appears. If the bound holds, larger thresholds cannot lead to a false negative even at the first allowed stage. For the increasing objective, the primes outside $J$ and the strict threshold see [the proof](orderproof.md).

For direct numerical recovery take the supremum of $K_n d_{\lambda\log\ell}(g)$ over **no** answers, with zero included. A finite yes answer can occur below the true limiting loss. See [the last section of the proof](orderproof.md).
