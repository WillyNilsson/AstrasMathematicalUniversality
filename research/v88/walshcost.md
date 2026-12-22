# What the permutations still cost

[Construction](walsh.md) · [Proof of the upper bound](walshproof.md) · [Checks](walshchecks.md)

Use $N=2^n$, $q=\sqrt N$ and input array $\delta_{ij}\delta_{kl}H_n(i,k)$. At each of the four sites, a label $s$ may read a different permutation of the input letters and apply scalar weights depending on the output letter. Weights may vanish, so injective partial matchings are allowed by extending to permutations. Write $b_{s,t}$ for an upper bound on the absolute weights at site $t$ of label $s$. Define

$$
 D=\sum_s \prod_{t=1}^4 b_{s,t}.
$$

## 1 · Both errors

Write $P$ for the sum of the images. Suppose entrywise

$$
 X_N=P+M Z+L,\qquad Z\text{ integral},\quad |L|\le e,\qquad 0\le e<1.
$$

Then

$$
 \boxed{M\ge q(1-e)+1+e\quad\Longrightarrow\quad D\ge q(1-e).}
$$

For exact equality with zero errors one can take $M$ arbitrarily large and $e=0$.

**Proof.** Read only the entries $(i,i,k,k)$. For one label they form

$$
 P_s(i,k)=a_i H_n(\pi(i),\sigma(k)) b_k .
$$

Indeed if the two horizontal input letters disagree, set $a_i=0$. Otherwise take the product of those two weights. Define $b_k$ in the same manner for the vertical pair. This works even if the two maps on either wire disagree arbitrarily. Walsh orthogonality and Cauchy–Schwarz give

$$
 \left|\sum_{i,k}P_s(i,k)\right|
 \le\sqrt N\,\|a\|_2\|b\|_2
 \le N^{3/2}\prod_t b_{s,t}.
$$

If $D<q(1-e)$, then $|P(i,i,k,k)|+1+e<M$ everywhere. So each corresponding $MZ$ vanishes and $P(i,i,k,k)\ge 1-e$. Summing gives $N^2(1-e)\le N^{3/2}D$, a contradiction.

## 2 · Two consequences

At precision $c\ge1$ in Eto's Definition 4.1 on these inputs, take $M=2^{cn},e=2^{-cn}$. For $n\ge2$ the hypothesis follows from $M\ge N\ge q+1$. Thus if the number of labels is $m$, and each product of four weight bounds is at most $B$, then

$$
 mB\ge 2^{n/2}(1-2^{-cn}).
$$

For $B=2^{o(n)}$ the limiting lower rate is $1/2$. This includes signed permutations. The matching construction for even $n$ uses at most $2\sqrt N-1$ terms. For odd $n$ tensoring with the two one-row restrictions at the last bit costs at most $2(2\sqrt{N/2}-1)$ terms for $n\ge3$. Those single-bit terms allow zeros, so this statement for all powers is for the class permitting zero weights. The argument for the lower bound is identical at odd $n$ since $H_n H_n^{\mathsf T}=NI$ by tensoring.

If $m=2^{\varepsilon n}$ or less, some label requires a product at least $2^{(1/2-\varepsilon)n}(1-2^{-cn})$. Some single leg then has an entry of size at least the fourth root of that number, taking the least uniform bound for each leg. This does **not** preclude a linear bit bound on heights. It isolates the scale of amplification any successful small-width construction of this kind would need.

## 3 · Why the sum of products appears

A factor of $2^j$ moved from one local matrix to another in the same label, with the reciprocal on the first, has no effect on the tensor or the product of the four actual maxima. A bound on just one leg could be defeated by such a change. The sum over labels permits very uneven scales. Our construction takes all local maxima equal to one. The lower bound concerns scaled permutations only. A map that adds several input letters into a single output letter may violate the factorization used in §1.
