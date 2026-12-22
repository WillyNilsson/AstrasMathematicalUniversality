# V88 · The averaging discrepancy determines a nonconstant law

[Sign test and notation](sumgap.md) · [Verification scope](gapchecks.md)

**Hand theorem.** Fix a known place, absolute value and rate $\lambda>0$ with the normalized individual prices and direct-sum widths of [the adelic set-up](reconstruction.md). Let $Q(T)=\mathbb E P(T)$ for a Radon law on those prices. Assume only the numerical discrepancies $J_Q$ from (32) are retained. The values used to calculate them may be discarded. Then

1. if the law is a point mass on ground price functions, every discrepancy vanishes and this information cannot tell different point masses apart;
2. otherwise the discrepancies determine the entire joint law of ground evaluations. For continuous local prices this determines the law on the completion as well.

Only binary sums of a tensor power and a scalar reference are needed. The result is local. It does not identify a coupling between different places. The discrepancy is a stronger observation than its sign or the validity of the product inequality.

## 1 · A curve one can read after forgetting the means

Let $X=P(T)$ and $m=\mathbb E X$. Use any fixed padded support of positive direct-sum width $b$ for $T$ and the scalar. The random variable is bounded by the local rules. Choose $a\in K^\times$ with $\delta=\lambda\log |a|_v>0$, for instance $1/p$ at a finite place over $p$ or 2 at infinity. For $k\ge1$ and real $t$ let $l$ be a nearest integer to $kt/\delta$. Then
$$
 \boxed{j_X(t)=\lim_{k\to\infty}\frac{J_Q(T^k,a^l)}k
     =\mathbb E(X-t)_+-(m-t)_+
     =\frac{\mathbb E|X-t|-|m-t|}{2}.}
\tag{35}
$$
A common scalar that clears denominators leaves the discrepancy unchanged. Negative powers of $a$ are allowed. The expressions use **the same sampled price** on all the factors of $T^k$.

For a finite $k$ the absolute error is at most $(b\log2+\delta/2)/k$. Indeed the direct sum on inputs $kx,l\delta$, divided by $k$, is within $[0,b\log2/k]$ above $\max(x,l\delta/k)$. The two errors are on the same side. For the threshold shift, the change in $\max(x,t)$ when increasing $t$ is between zero and the increase, uniformly in $x$. Subtract the change at the mean. This gives the stated bound.

## 2 · Why the missing mean reappears

The curve is zero off any interval $[L,U]$ supporting $X$. It equals $\mathbb E(t-X)_+$ to the left of $m$ and $\mathbb E(X-t)_+$ to the right. Thus it is convex on each side, has height $h=\mathbb E|X-m|/2$ at $m$ and, for $D=U-L>0$,
$$
 0\le j_X(t)\le h\left(1-\frac{|t-m|}{D}\right)
 \quad(L\le t\le U).
\tag{36}
$$
This follows by the chords from the peak to the two endpoints. If $X$ is nonconstant, $h>0$ and $m$ is the unique maximizer. The peak is the mean that was subtracted in (32).

Now add back $(m-t)_+$ to get $C_X(t)=\mathbb E(X-t)_+$. The right derivative of $C_X$ is $-\Pr(X>t)$ by bounded convergence. Equivalently the negative forward difference quotients approach that probability. In particular atoms at $t$ are excluded. This determines the full marginal law. Also
$$
 \int_L^U j_X(t)\,dt=\tfrac12\operatorname{Var}X
$$
by integrating each positive part. This gives covariance by polarization on products, even without locating the peaks.

**Example.** Two equally likely values 1 and 5 give a curve with endpoints 1 and 5 and peak of height 1 at 3. Two equally likely values 2 and 4 have the same mean 3 but peak height $1/2$. Every constant value gives exactly the zero curve.

## 3 · Constants and correlations

If there is any random ground evaluation, choose one and call it $Y=P(R)$. When $j_X$ is zero, $X$ is constant, say $c$. The curve of $P(TR)=c+Y$ has peak at $c+\mathbb E Y$. Subtract the peak location for $Y$ to recover $c$ exactly. The same procedure covers products that happen to be constant even though individual components are random.

For a finite list $T_i$ the method now gives the distributions of all $\sum_i n_i P(T_i)$ with $n_i$ nonnegative integers. Take the expectation of the exponential. This supplies every mixed moment of the bounded positive variables $\exp P(T_i)$, with the **joint** evaluation in each monomial. Polynomials are dense on the compact box, giving the joint law. Continuous functions of finitely many coordinates separate prices, and the same compactness or Radon argument as in [the earlier recovery theorem](reconstruction.md) gives the law as claimed. If each individual coordinate is almost surely constant, its equality set contains the support. All these equality sets therefore hold on the support simultaneously, so no additional random case is missed.

This step would fail if fresh independent prices were drawn for each factor. For example, two binary coordinates with identical individual laws can have constant sum if coupled oppositely and variable sum if coupled identically. The product test distinguishes them.

## 4 · How much precision is needed?

If an approximation to the curve has uniform error at most $\epsilon$ on $[L,U]$ and a maximum at $\widehat m$, then (36) gives
$$
 |\widehat m-m|\le 2D\epsilon/h
$$
for $h>0$. For a grid of mesh $\eta$, the loss in comparing the true peak with the nearest grid value is at most $\eta$ by the 1-Lipschitz bound in §1. Replace $2\epsilon$ by $2\epsilon+\eta$. The factor $1/h$ warns of the ambiguity near a constant. For a known random reference with positive height $h_Y$, the height of $X+NY$ is at least $Nh_Y-h_X$ by the reverse triangle inequality, regardless of correlation. This can prevent a vanishing denominator for a bounded list of inputs. Errors in the reference mean then carry a factor $N$ in the subtraction.

There is also a bound for histograms compared in the one-dimensional Wasserstein distance. Let two laws supported in the same interval have call curves within $\xi$ uniformly. Then
$$
 W_1\le \sqrt{2D\xi}.
$$
For a direct proof let $\rho$ be the first measure minus the second and $F(s)=\rho([L,s])$. For $s\in[L,U]$ the difference of the call curves equals $-\int_s^U F(t)\,dt$. Integrate against $\rho(ds)$, switch the finite integrals, and obtain $-\int_L^U F(t)^2\,dt$. The total variation of $\rho$ is at most two, and Cauchy–Schwarz bounds $\int|F|$, the one-dimensional Wasserstein distance. One can take $\xi$ equal to the discrepancy of the two centered curves plus the difference in means in absolute value. No claim is made of comparable stability for recovering high-dimensional joint laws from moments.

The scalar proofs of strict Jensen, peak stability, the approximation at a specified threshold and recovery of a bounded nonconstant real distribution are in [the formal core](gapchecks.md). The tensor interpretation, covariance, joint recovery and Wasserstein bound are hand arguments.
