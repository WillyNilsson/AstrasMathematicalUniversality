# V88 · From the AAC ground bound to the normalized price with two binary wires

[Proof](binaryproof.md) · [Keeping restrictions between choices](binaryfamily.md) · [All finite places](allprimes.md) · [Checks](binarychecks.md) · [Earlier large product of labels](anchors.md) · [Two possible meanings of a common price](stable.md)

**Hand theorem for review.** There is an explicit input operation that recovers the OpenAI normalized pointwise bound from the unpinned AAC one, without assuming the two values coincide on the original input. Use a single direct sum of the input and two ordinary binary wires. As the accuracy increases, **all array dimensions stay fixed**. The four wire positions and a rational integer coefficient vary. There is also a version that keeps a prescribed family of laws together, instead of reselecting a different law at each prime.

## 1 · One measurement

Fix a nonzero integral placed tensor $T$ over a number field $K$, a homogeneous geometric log functional $H$ with the ERH rules, and a common rate $\lambda>0$. Use a finite nonempty set $I$ of nontrivial finite places. Let $n_v$ be their usual local degree weights. Use $N_v$ for the maximum absolute value of the entries. Take any explicit $u\ge H(T)$ independent of the integer $n$ below. For instance send a wire from one point to each leg and contract at the point, as in [the full-record construction](record.md).

For $n\ge1$ put one **binary** wire $W_{n,i}$ between $-ne_i$ and $ne_i$ for each coordinate axis $i=1,2$. Each has geometric log value $h_n=2n\log2$. Let $S_n$ contain the input sites and the four endpoints, with width $b_n=w(S_n)$. Use just this union. For all sufficiently large $n$ the input lies strictly inside the diamond and $b_n=2\sqrt2\,n$. One may restrict to those $n$ from the outset.

For each **distinct rational prime** below $I$, put
$$
 l_{p,n}=\max\left(0,\left\lceil
       \frac{u+b_n\log n-h_n}{\lambda\log p}
                    \right\rceil\right),\qquad
 s_n=\prod_p p^{l_{p,n}}.
$$
Now use the **same integral tensor** at every selected place,
$$
 Y_n=(s_nT)\ \oplus_{S_n}\ W_{n,1}\ \oplus_{S_n}\ W_{n,2}.
\tag{36}
$$
Pad each of the three branches by one-dimensional legs before the direct sum. An old index of size $d$ becomes $d+2$ and each fresh endpoint has size 4 when sites are distinct and grouped. The dimensions do not grow with $n$. For fixed data the bit length added by $s_n$ is $O(n\log(n+1))$. This asserts no efficient evaluation of the optimized price.

Write $c_{v,n}=-\lambda\log|s_n|_v=\lambda l_{p,n}\log p$ at $v\mid p$. No extra ramification factor appears with absolute values extending the rational ones. Define the known increasing function
$$
 S_{v,n}(x)=b_n\log\left(2e^{h_n/b_n}
                      +e^{(x-c_{v,n})/b_n}\right).
\tag{37}
$$
The set $S_n$ labels positions; $S_{v,n}$ is the scalar function. Both are fixed before querying a local price.

## 2 · The conversion

Let $F_v=p_{v,\lambda}$ be the [unpinned decomposition bound](minorants.md), with the [AAC interpretation](bidirectional.md) at $t_v=\lambda\log p/e_v$. Let $B_v$ be the maximum over normalized whole-plane finite prices under $H+\lambda\log N_v$. Define the loss on the right as $+\infty$ when this class is empty. Then
$$
 \boxed{\quad
 \sup_n (1+2n)\,[S_{v,n}(H(T))-F_v(Y_n)]
 =\lim_{n\to\infty}(1+2n)\,[S_{v,n}(H(T))-F_v(Y_n)]
 =H(T)-B_v(T).\quad}
\tag{38}
$$
Every finite reading on the left is nonnegative and is a **lower bound** on the desired loss. It need not increase with $n$. One may sum with weights $n_v$ over $I$ **before** taking the supremum or limit, even with split and ramified primes. When the normalized class exists there is also a value formula requiring no evaluation of $H(T)$ once $u$ is given,
$$
 B_v(T)=\lim_{n\to\infty}(1+2n)\,[F_v(Y_n)-S_{v,n}(0)] .
\tag{39}
$$

The individual price already knows the normalized costs of the two wires. The unpinned supremum might try to gain on $T$ by lowering those costs. In the exponentiated sum the coefficient of $T$ is made small enough that **one** lost amount on a wire must be worth at least $n$ times as much on the input branch. This is the basic inequality in [the proof](binaryproof.md). The limit enforces both axes and hence the whole normalization. The bit costs and the factor $1+2n$ reflect the price of this operation. Reading a normalized loss to error $\epsilon$ from the displayed finite expression requires controlling the input log value to error $\epsilon/(1+2n)$ before allowing for the convergence error. No uniform convergence rate is claimed.

## 3 · Interpreting the stronger version

For a fixed law on already normalized prices, the identical operation sends its mean back to the **same mean**. For a compact family of tuples of possibly unpinned laws, maximizing the **weighted sum** on $Y_n$ and applying the correction recovers an optimization over the tuples in the original family supported on normalized prices at the selected places. No independent new choices are inserted. [The family theorem](binaryfamily.md) gives the formula and a simultaneous feasibility test when common mixtures are allowed.

In particular the result provides an explicit way of transferring the optimized numerical information. It does not derive (38) from a yes/no statement of the product inequality, prove that the unmodified bounds on $T$ agree, or identify the choices of two independent existence proofs. For these distinctions see [the common multiplier criterion](stable.md) and [the direct-sum discrepancy](sumgap.md).

The new step after [the two-axis construction](anchors.md) is to replace a growing product of large labels by two binary summands, with an explicit one-sided bound and a joint choice of laws. The arithmetic interpretation still depends on the earlier hand results and their cited sources.
