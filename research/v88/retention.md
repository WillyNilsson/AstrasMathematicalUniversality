# V88 · From one congruence to a price bound

**Status.** Hand proof for review. The calculation uses an ordinary sum inequality at one placement. [Integer carries](carries.md) applies it to modularity. [Signed extraction](extraction.md) explains how to change the norm while keeping a homogeneous flat fixed. Read [the source comparison](comparison.md) for what follows from earlier work.

## 1 · A finite bound from an asymptotic test

Fix a placement of positive width $w$. Use a function $R$ equal to zero at zero, positive on other arrays, invariant under nonzero rational scaling, multiplicative on ordered tensor products at this placement and subadditive under ordinary sums of arrays in the same format. For a flat put $R(T)=\exp(F(T)/w)$ on nonzero tensors. The sum inequality follows by folding the shared label of a direct sum. All products below keep the same placement. Alphabets can grow.

Let $N$ be a multiplicative size on integral arrays, positive and at least one away from zero. Examples are the entrywise $\ell_1$ and Frobenius norms. Use the following hypothesis at a finite list $P$ of primes. For a fixed nonzero integral $X$, if along an unbounded sequence of positive integers $m$ one has integral $W_{p,m}$ with
$$
X^{\otimes m}\equiv W_{p,m}\pmod{p^{e_{p,m}}},\qquad
R(W_{p,m})\le e^{-\gamma m}R(X)^m\quad(p\in P)
$$
for one $\gamma>0$ and integers $e_{p,m}\ge0$, then
$$
\limsup_m\frac1m\sum_{p\in P} e_{p,m}\log p\le\log N(X).
\tag{1}
$$
This formulation includes a zero approximant. For $N=\|\cdot\|_1$ this is [Eto v2, Definition 5.2(b)][eto] at $X,P$. Use $s=F(X)-w\gamma$. There is no height restriction on $W_{p,m}$.

For $u\ge0$ put
$$
\beta(u)=\sup_{z>1}\left(1-\frac{\log(1+zu)}{\log z}\right).
\tag{2}
$$
It lies in $[0,1]$, has $\beta(0)=1$, is positive exactly for $u<1$ and tends to one as $u\downarrow0$. For $u>0$ the expression tends to zero as $z\to\infty$. For the limit at zero one can hold $z=2$ fixed.

**Claim.** Given (1), every collection of one-shot congruences $X\equiv B_p\bmod p^{b_p}$ with $B_p$ integral, $b_p\in\mathbb N$, obeys
$$
\boxed{\quad\sum_{p\in P} b_p\log p\
 \beta\!\left(\frac{R(B_p)}{R(X)}\right)\ \le\ \log N(X).\quad}
\tag{3}
$$
Conversely (3) for all $X$ in all power formats implies (1), by applying it to $X^{\otimes m}$, using multiplicativity and the common lower bound $1-\log(1+2e^{-\gamma m})/\log 2$ for the factors. One can take a singleton $P$ in both statements. For finite $P$ and integral $B_p$, one can also reduce (1) to the single composite modulus by the Chinese remainder theorem and the ordinary sum inequality. This last observation does not replace a composite base by a fixed prime.

For a single prime and $Q=p^b>1$, write $\delta_N=1-\log N(X)/\log Q$. Then (3) says
$$
 z^{\delta_N}\le 1+z\, R(B)/R(X)\qquad(z>1).
\tag{4}
$$
In particular at $z=2$ the coefficient of $R(B)/R(X)$ is **two**. With the Frobenius norm compare the coefficient three in [Rodgers, Theorem 2.2, (2.6)][r] and Eto's (7). The left side there is an exponential, $2^\delta$. This distinction matters especially near zero. We make no optimality claim.

## 2 · Regroup before estimating

Fix a prime with $\beta(u)>0$, $u=R(B)/R(X)$. Choose $0<t<1$ and $z>1$ with $1+zu<z^t$. One can make $1-t$ arbitrarily close to $\beta(u)$ from below. In the expansion of $(B+(X-B))^{\otimes m}$ retain exactly the words with more than $tm$ occurrences of $B$. Write $W$ for their sum. Each discarded word contains at least $\lceil(1-t)m\rceil$ differences, giving the required congruence with exponent $b\lceil(1-t)m\rceil$.

Now expand the differences **in the retained words**. Every summand is a signed ordered product of $X$ and $B$ with $B$ at a set $S\subseteq[m]$ of positions of size $>tm$. All terms with the same $S$ give just one integer multiple of that tensor. Explicitly for $r=\lfloor tm\rfloor+1$ and $j=|S|\ge r$ the multiplier is
$$
\sum_{i=r}^j(-1)^{j-i}\binom ji=(-1)^{j-r}\binom{j-1}{r-1}.
$$
The identity follows by Pascal's rule. We only need that it is an integer. Its magnitude is free by scalar invariance. There is no collection across distinct ordered subsets. Thus
$$
\frac{R(W)}{R(X)^m}
\le\sum_{j>tm}\binom mj u^j
\le \left(\frac{1+zu}{z^t}\right)^m .
\tag{5}
$$
This is where estimating each difference separately would instead introduce a factor $1+u$ on the other letters. The estimate includes $u=0$.

Run this for each prime independently at the same $m$. Where $\beta(u)=0$ take $W=0$ and exponent zero. Finiteness of $P$ gives a common strict exponential gap. Apply (1), then take the suprema to get (3). No estimate of the size of the multipliers at infinity is used.

## 3 · Boundary and checks

The proof applies with zero exponents, signs, repeated positions and simultaneous primes. A sum of powers indexed just by the counts would in general give the wrong tensor. The two words $X\otimes B$ and $B\otimes X$ can have disjoint support. Even on a single ordered subset, ignoring the integer multiplier changes the congruence. For $m=3,r=2$ the all-$B$ coefficient is $-2$.

For a scalar $X$ and vanishing $B_p$, (3) reduces to divisibility. For matrices with $N=\|\cdot\|_2$ a maximal minor gives the stronger simultaneous factor $(1-u)_+$ [Eto v2, Proposition 5.5][two]. No such minor is assumed here. [The exact checks](checks.md) expand the ordered words, separately verify the congruences and challenge the two-carry calculation.

[eto]: https://hexagonmath.org/pdf/2612.04265v2#page=21
[two]: https://hexagonmath.org/pdf/2612.04265v2#page=22
[r]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-2.md
