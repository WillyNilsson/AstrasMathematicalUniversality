# V88 · Can small polynomial tests detect a missing common rule?

[Finite proof](repeatproof.md) · [Matrix and geometric consequences](repeatobserve.md) · [Checks and handoff](repeatchecks.md)

**Claim for review.** Our comparison asks whether a given plane geometry admits one modular geometry below it on every tensor. A failure would require a cheaper replacement for a pair of crossed wires. It would have to pass many tests at once, even tests that multiply entries of **the same replacement** together. This gives another way to look for a positive solution. Find just one short equation witnessing the failure of any proposed replacement.

Use [the square convention](quadgrid.md), with an ordinary flat $F$ over a fixed number field, rational restriction $F_0$, alphabet $P$ and $t=\log P$. Write $D=D(P)$ for the two identity wires on opposite pairs of the four unit axes. Thus $D_{ijkl}=[i=k][j=l]$ in cyclic order, $F_0(D)=4t$ and the scale of a direct sum is $\Delta=2\sqrt 2$. Coefficient mass is the sum of absolute values after collecting monomials. All logarithms are natural unless a base is shown.

## 1 · The test

Consider the following property.

> For each $\epsilon>0$ there exist arbitrarily large $P$ such that every nonzero integer array $S$ in this format with
> $$
> \|S\|_2\le e^{t^2},\qquad F_0(S)\le(4-\epsilon)t
> $$
> admits an integer polynomial of degree at most $\sqrt{\log t}$ and mass at most $\exp(t^{3/2})$ with $f(S)=0$ and $f(D)\ne0$.

This is equivalent to (Err) for $F_0$, hence to existence of one modular flat $G\le F$ by [the comparison](lower.md) and [ascent](ascent.md), with their cited inputs. The direction from (Err) follows from [unitrow](unitrow.md) with one **linear** equation of mass at most $128P^{25}$, even with $f(D)=1$. For the converse we prove a stronger prediction.

## 2 · If (Err) fails

There exists $\epsilon>0$ such that for every fixed $1<\theta<2$ there exists $c>0$ with the following property. At **every sufficiently large** $P$ there is one $S$ as above with
$$
 \boxed{\quad f(S)=0\ \Longrightarrow\ f(D)=0\quad} \tag{35}
$$
for **all** integer polynomials of degree at most $c\log t$ and coefficient mass at most $\exp(t^\theta)$. The choice of $f$ may depend on $S$. This immediately contradicts the test with $\theta=3/2$. More generally any positive degree budget at least one and $o(\log t)$ works in the equivalence, with mass $\exp(t^\theta)$ for any one fixed $1<\theta<2$.

**Proof.** By [the grid theorem (22)](quadgrid.md) there are $\epsilon_0,\eta,C>0$ independent of $\theta$. Choose an integer $L\ge1$ with $1/L\le\eta$. Set
$$
 B=\lceil 4t^\theta\rceil,\quad T=2^{\lfloor B/2\rfloor},\quad
 c=\frac{2-\theta}{2\log(2(L+1))},\quad k=\lfloor c\log t\rfloor .
$$
For large $P$, $k\ge1$, $T\ge e^{t^\theta}$ and $k^kT\le2^B$. For $0\le i<k$ apply (22) at log-height $A_i=LB(L+1)^i\log 2$. These heights lie in $[Ct,t^2]$ by the estimate below. This gives integer $U_i$ with $F_0(U_i)\le(4-\epsilon_0)t$, maximum entry size at most $2^{LB(L+1)^i}$ and the required linear implication at mass $2^{B(L+1)^i}$. All are in the same format.

Use [the finite construction](repeatproof.md) to get $S$ satisfying (35). Its log maximum entry bound is
$$
  LB(L+1)^k[2+(k+1)(3+2^k(k+2))]\log 2
     = O_L(B k^2(2(L+1))^k)
     = O_L((\log t)^2 t^{1+\theta/2})=o(t^2). \tag{36}
$$
The norm adds at most $2t$ to the log bound. A coordinate equal to one on $D$ ensures $S\ne0$. Finally $S$ is a linear combination of the $k$ arrays, hence
$$
 F_0(S)\le \max_i F_0(U_i)+\Delta\log k\le(4-\epsilon_0/2)t
$$
eventually, by scalar invariance and the ordinary sum estimate. Take $\epsilon=\epsilon_0/2$.

The proof needs no claim that any flat actually fails. In particular we have no contradiction to the existence of modular geometries. [The consequences](repeatobserve.md) involve one fixed price, or one fixed supremum of prices, measured on the outputs. These are distinct from a statement of equality between independently chosen arithmetic witnesses.
