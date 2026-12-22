# V88 · Proof of the binary measurement

[Construction and claims](binaryread.md) · [Family version](binaryfamily.md)

Use one selected finite place. Suppress its subscript and put $H_0=H(T)$. All prices in this proof are in log units. Let $\mathcal M$ denote the compact family of additive unpinned minorants in [minorants §3](minorants.md), with upper bound $H+\lambda\log N_v$. Thus $F(X)=\max_{P\in\mathcal M}P(X)$. A normalized price is an element with the specified whole-plane shared-label costs. We use [anchors §§2–3](anchors.md) for the implication from exact values on the two expanding axes to full normalization. This is the rigidity input, distinct from the numerical argument here.

## 1 · An inequality before taking any maximum

Define
$$
 d_n(P)=2h_n-P(W_{n,1})-P(W_{n,2})\ge0.
$$
For each price this is nondecreasing. A longer wire can be supplied from a shorter concentric wire by adding two straight connectors; the upper costs of the connectors add to the geometric length difference times $\log 2$. Also $d_n(P)\le 2h_n$ by projection onto unit entries. The common zero set of the $d_n$ is precisely the normalized class by the two-axis result. Each $d_n$ is continuous in the topology of ground evaluations.

The crucial estimate is
$$
 \boxed{P(Y_n)\le S_n^{\rm loc}\!\big(P(T)-n d_n(P)\big),}
\tag{40}
$$
where $S_n^{\rm loc}$ denotes (37) at this place. For a normalized price one has equality with $d_n=0$ by the direct-sum law. For an unpinned price the ordinary soft bound at $b=b_n$ suffices, applied to the three branches padded with zeros. Set
$$
 A=e^{(P(T)-c_{v,n})/b},\quad M=e^{h_n/b},\quad
 x_i=e^{(P(W_{n,i})-h_n)/b}\in(0,1].
$$
Then $e^{P(Y_n)/b}\le A+M(x_1+x_2)$. The coefficient choice ensures $M\ge n A$ since $P(T)\le H_0\le u$. Use
$$
 1-(x_1x_2)^n\le n(1-x_1x_2)
                    \le n((1-x_1)+(1-x_2)).
$$
It follows that $A+M(x_1+x_2)\le 2M+A(x_1x_2)^n$. Taking the log gives (40). In particular the following sandwich holds if there is a normalized price:
$$
 S_n^{\rm loc}(B(T))\le F(Y_n)
 \le S_n^{\rm loc}\!\big(F(TD_n)-H(D_n)\big),
$$
where $D_n=(W_{n,1}W_{n,2})^n$ is the **old** large label. This last display is for comparison with the earlier argument only. The new input (36) does not contain $D_n$.

## 2 · Recover the scale

Write $s=S_n^{\rm loc}$ in this section and $k_n=1+2n$. For every fixed $L\ge0$ put
$$
 \theta_n(L)=\frac{k_n}{1+2\exp((h_n+c_{v,n}-H_0+L)/b_n)} .
$$
For $x\ge0$,
$$
 \theta_n(L)\min(x,L)\le k_n[s(H_0)-s(H_0-x)]\le x.
\tag{41}
$$
In fact $s'(z)=(1+2\exp((h_n+c_{v,n}-z)/b_n))^{-1}$. On $z\le H_0$ this derivative is at most $1/k_n$. On $[H_0-L,H_0]$ it is at least $\theta_n(L)/k_n$. Integrate on that interval or use the mean value theorem. The upper bound uses $u\ge H_0$.

For all sufficiently large $n$ we have
$$
 0\le h_n+c_{v,n}-u-b_n\log n <\lambda\log p.
$$
Indeed $h_n/b_n$ stays bounded, so the positive rounding case eventually applies. Thus $\theta_n(L)\to1$ as $b_n\to\infty$ for each fixed $L$. This controls every fixed bounded range uniformly and says nothing about the rate of approach of a moving optimizer.

## 3 · Why no illegitimate exchange of limits is needed

Define
$$
 R_n(P)=k_n[s(H_0)-P(Y_n)].
$$
For every unpinned price, (40) and (41) imply
$$
 R_n(P)\ge\theta_n(L)
       \min\!\left(H_0-P(T)+n d_n(P),L\right)\ge0.
\tag{42}
$$
For normalized $P$ one also has $R_n(P)\le H_0-P(T)$ and convergence to that difference. These inequalities already prove the pointwise version. If a sequence of minimizing prices has bounded residual along a subsequence, every cluster point has $d_N=0$ for every fixed $N$. Otherwise (42) at arbitrary $L$ gives a contradiction since $d_n\ge d_N$. The cluster point is normalized. Choose $L$ above $H_0-\lambda\log N_v(T)$, an upper bound on $H_0-P(T)$ by projection. Then (42) bounds the liminf along this subnet by at least the loss of the limiting normalized price. Use a subnet along the original liminf. If the class is empty no bounded subsequence can exist. If nonempty a maximizing normalized price gives the reverse bound at every $n$. This proves (38), including the supremum equality. The same scale estimate at $x=H_0$ proves (39) by subtraction.

All arguments used a positive rate and a nontrivial absolute value. No claim is made that a logarithmic order shift at a trivial valuation can be used to implement the attenuation in (36).
