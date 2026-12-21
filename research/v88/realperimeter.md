# V88 · One perimeter test without a chosen prime

**Status.** Hand corollary conditional on the [binary extraction input](extraction.md) used in [perimeter](perimeter.md). The arithmetic in the test itself uses only rational arrays, ordinary absolute values and the given log geometry. The stronger height bound for the modular variant uses [window §2](window.md).

Take the $N=4m$ equally spaced binary sites on the boundary of the unit square of [perimeter §1](perimeter.md), width two. Write $F_N$ for the log value of a specified homogeneous rational flat on that format. For $N\ge4$ consider two tests.

1. Maximize $F_N(Y)-F_N(D)$ for $Y$ a nonzero integer array and $D$ a rational array with
   $$
   \|Y-D\|_1\le 1/4,\qquad
   \|D\|_1\le 2^N,\qquad
   aD\ \text{integral for some integer }1\le a\le2^N .
   \tag{1}
   $$
2. Choose **any** integer $M\ge2^N$, independently at each size. Maximize $F_N(X)-F_N(B)$ over integer arrays with
   $$
   0<\|X\|_1\le M/4,\qquad
   \|B\|_1\le M\,2^N,\qquad
   X\equiv B\pmod M .
   \tag{2}
   $$

Both tests are finite. For either, if the flat passes the Frobenius arithmetic criterion on every placement, the maximum is at most $2\log(33(1+N))$. Otherwise **both** maxima are at least $\epsilon N$ for all sufficiently large $N=4m$ for some $\epsilon>0$. The constants are independent of $M$. The second conclusion holds even if one minimizes the maximum over the choice of $M$.

## Proof

In the positive case the residual product inequality holds by [Rodgers R2 Theorem 2.2][r]. Use $R=\exp(F_N/2)$ and $\|\cdot\|_2\le\|\cdot\|_1$ in [window §2](window.md) with $s=N\log 2$. For (1) take the unit ideal. For (2) take $Y=X-B,\ D=-B$ as in [idealtest §2](idealtest.md). The bound is uniform even though the number of sites changes.

In the negative case, [perimeter (5)–(10)](perimeter.md) gives, at every sufficiently large multiple of four $n$, integral $U,V$ on the $n$-site perimeter satisfying, for fixed $c>0$ and $C\ge1$,
$$
 U\equiv V\bmod 2^n,\qquad
 0<\|U\|_1\le 2^{(1-c)n},\qquad \|V\|_1\le 2^{Cn},
 \qquad F_n(U)-F_n(V)\ge c n.
\tag{3}
$$
Here the strict slack in (10) of that proof supplies $c>0$. The bound for $V$ uses (7) there and at most $2^n$ entries, not the weaker $2^{n^2}$ cap in its statement.

Choose a fixed integer $l>4(C+1)$, set $n=4\lfloor N/(4l)\rfloor$, and embed the $n$ sites in distinct nearby $N$ sites by rounding their cyclic positions down. The displacement of each is at most $4/N$. Fill unused sites with a fixed basis vector. The price changes by at most $4n\log(2)/N$ for each of $U,V$, by the movement bound. All sizes and congruences are preserved. In particular with $R=\exp(F_N/2)$ the ratio $R(V)/R(U)$ is exponentially small in $N$.

Use
$$
 Y=(U-V)/2^n,\qquad D=-V/2^n.
$$
This gives (1) with denominator $2^n$, error at most $2^{-cn}$ and $\|D\|_1\le 2^{Cn}$. The ratio $R(Y)/R(D)$ is at least $R(U)/R(V)-1$, by subadditivity and scalar invariance. To get (2), round $M$ to a nearest multiple $L$ of $2^n$, then put $X=MY-LD$ and $B=-LD$. Both are integral. The ratio $R(X)/R(B)$ is at least $R(Y)/R(D)-1$, and
$$
 \|X\|_1\le M2^{-cn}+2^{(C+1)n},\qquad
 \|B\|_1\le (M+2^n)2^{Cn}.
$$
The choice of $l$ makes (2) hold for every $M\ge2^N$ once $N$ is large. This proves the claimed simultaneous alternative.

## Consequences for comparison

A constant absolute error, one-bit local alphabets, one prescribed shape, and a linear bit bound on one common denominator suffice in (1). For (2), even $M=2^N$ now needs only $2N$ bits of absolute-sum budget for the larger array. One can instead use new large primes at each size. Neither test requires comparison of two independently chosen global functionals. Use [separation](separation.md) for that different question.

What is still needed for a positive universality answer is an intrinsic reason for the loss in (1) to be $o(N)$ along some unbounded sequence for an arbitrary geometric, or at least modular geometric, functional. Ordinary continuity on one fixed format does not supply that bound. The format has $2^N$ coordinates and grows with $N$.

[r]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-2.md
