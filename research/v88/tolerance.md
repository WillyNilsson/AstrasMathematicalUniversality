# V88 · How much real error can the square test tolerate?

[Proof](toleranceproof.md) · [Other targets and fields](tolerancecode.md) · [Sources, checks and handoff](tolerancechecks.md)

**Claim for review.** For a given rational flat the usual square test implies a finite lower bound in terms of just two real sizes. It works even when the small error has almost the entire Frobenius norm of the target. Conversely a single choice of how to approach that radius, checked just at unbounded binary sizes, implies the usual test. The implications between the tests do not require any arithmetic existence theorem. The connection to a common modular geometry uses [the lower comparison](lower.md).

The point of combining the arguments is the **order of summation**. Sum the highly divisible part first, as in the [Alpöge–anonymous–Claude grid][aac]. Then use a squared norm for the remaining real error as in [OpenAI ATG §8][atg]. A large denominator can be harmless in this order. A large real size still matters. These are sufficient estimates and equivalences of tests. There is no priority claim.

## 1 · A finite estimate for one geometry

Use natural logarithms and a flat $F$ as in [Eto v2, Definition 3.1][eto]. The four sites are $-e_1,-e_2,e_1,e_2$. Put $D_{ijkl}=[i=k][j=l]$ on $q\ge2$ symbols. Its Frobenius norm is $q$, its value $w=4\log q$ by the two wires and the width of the support $\Delta=2\sqrt2$. Every nonzero array of this format costs at most $w$, by four wires from the origin. Put $F(0)=-\infty$ in value inequalities.

Assume **(Err)**, the statement in [lower §1](lower.md) for this $F$. It says that for every $k\in\mathbb R,\epsilon>0$ and all sufficiently large $q$, a decomposition $D/2=Y+Z+E$ with $Y$ rational, $Z$ integral, $\|Y\|_\infty\le q^k$ and $\|E\|_\infty\le q^{-6}$ implies $F(Y)\ge(4-\epsilon)\log q$. Here and below the infinity norm is the largest absolute entry. We need no uniformity across $F$ and no homogeneity.

Now fix **any** one decomposition
$$
 D=T+L+G,\qquad T,L\text{ rational},\qquad G\in2\mathbb Z\ \text{entrywise}.
$$
For each letter $X=T,L,G$ set
$$
 u_X=\|X\|_F/q,\qquad p_X=\exp((F(X)-w)/\Delta),\qquad p_0=0
 \ \text{for a zero array}.
$$
Here the subscript $F$ on the norm means Frobenius. The test on the large squares forces a bound at this **one** size. For all real $a,x,z$ with $x\le0,\ z\ge0$,
$$
 \boxed{\quad e^x u_T+u_L<e^{ax}\quad\Longrightarrow\quad
          e^{az}\le e^z p_T+p_L .\quad} \tag{1}
$$
One can even replace the left side of the strict comparison by
$$
 M(x)=\max_{|v|=e^x}\|L+vT\|_F/q
 =\sqrt{u_L^2+e^{2x}u_T^2+2e^x|\langle L,T\rangle|/q^2}.
 \tag{2}
$$
The norm of the ideal crossing is a lower bound for $\|D-G\|_F$, since every diagonal entry is odd. Hence $u_T+u_L\ge1$. Neither the denominator of $T$ nor the value of $G$ occurs in (1).

## 2 · Two useful consequences

Write $d=w-F(T)$. Each admissible $a>0$ gives $a\le e p_T$ by $z=1$, $p_L\le1$ and $1+a\le e^a$. In particular $T\ne0$ and $d\le\Delta(1-\log a)$. Optimizing in $z$ instead gives $p_T\ge a(1-a)^{(1-a)/a}$ for $0<a<1$, by taking $e^{az}=1/(1-a)$. For $L=0$ take any $a<1$ and sufficiently negative $x$, then $a\uparrow1$. This recovers $F(T)=w$ for every integral lift.

* **Relative error.** If $u_L<1$ and $B>0$ satisfies $e^{-B}u_T\le(1-u_L)/2$, take $x=-B,\ a=(1-u_L)/(4B)$. The premise of (1) follows from $1-(1-u_L)/2<1-(1-u_L)/4\le e^{ax}$. Thus
  $$
   d\le\Delta\left(1+\log\frac{4B}{1-u_L}\right). \tag{3}
  $$
* **Power bounds.** If $u_L\le q^{-\delta},\ u_T\le q^K$ with $\delta>0,\ K\ge0,\ q^\delta>4$, take $x=-(K+\delta)\log q$, $a=\delta/(2(K+\delta))$. Now $2q^{-\delta}<q^{-\delta/2}$, so
  $$
   d\le\Delta\left(1+\log\frac{2(K+\delta)}{\delta}\right). \tag{4}
  $$
  This loss is bounded independently of $q$.

In the original half-crossing notation one may therefore replace the entry error $q^{-6}$ by $q^{-1-\eta}$ for **any fixed** $\eta>0$ and obtain an additive constant in place of $\epsilon\log q$. Indeed set $T=2Y,\ L=2E,\ G=2Z$. The $q^4$ entries give $u_L\le 2q^{-\eta},\ u_T\le 2q^{k+1}$. Use $\delta=\eta/2,\ K=\max(0,k+2)$ for $q^{\eta/2}>4$ and $F(2Y)=F(Y)$. The statement is an implication from the original test. It does not assert that every flat passes it.

## 3 · One test, approaching unit relative error

Set $t=\log q\ge2$. Consider this single requirement on all decompositions at size $q$:
$$
 \boxed{\quad u_T\le e^{t^2},\qquad u_L\le1-\frac1t
 \quad\Longrightarrow\quad F(T)\ge4t-\Delta(1+\log(8t^3)).\quad} \tag{5}
$$
Then the following are equivalent.

1. The original (Err).
2. Inequality (1) on every square, even with (2).
3. Test (5) for every size with $t\ge2$.
4. Test (5) at **arbitrarily large** $q=2^k$.

For $2\Rightarrow3$ use (3) with $B=2t^2$ since $e^{-t^2}\le1/(2t)$. The [grid proof](toleranceproof.md) gives both $1\Rightarrow2$ and $4\Rightarrow2$, even with a more general unbounded sequence in 4. For $3\Rightarrow1$ the original errors give $u_L\le2q^{-5}$ and $u_T\le2q^{k+1}$ for fixed height exponent $k$. The loss in (5) is $o(t)$. The remaining implication is immediate.

Consequently, by [lower §1](lower.md) with its cited square lemma for modular flats, each condition tests for **one** modular $H\le F$ everywhere. If $F$ is minimal among geometric flats then $H=F$. The sparse test can use rational entries with arbitrary denominators. A good size must work for all the indicated arrays at once.

## 4 · Why two restrictions remain

1. **Real size.** Use labels $0,\ldots,q-1$, put $s=qi+j,\ r=qk+l$, and take $T_{ijkl}=2^{h(s-r)}$ for an integer $h\ge1$. This is a product of four vectors, of value zero. It equals the crossing on the diagonal. For $s>r$ take $G=-T$, and for $s<r$ take $L=-T$, with all unspecified errors zero. Then $G$ is even integral and $u_L^2\le\sum_{j\ge1}4^{-hj}=1/(4^h-1)$. The sup norm of $T$ is $2^{h(q^2-1)}$. Thus even arbitrarily small error cannot rescue a size-free bound.
2. **Slack.** Retain just one diagonal entry as $T$ and set $G=0$. Now $u_T=1/q$, $F(T)=0$ and $u_L=\sqrt{1-1/q^2}<1$. One cannot just replace the slack in (5) by strict inequality at each size and retain its conclusion.
3. **Which estimate helps.** Take $R_{ijkl}=[i=j][k=l]$, $L=R/4+2^{-q^2}e$ with $e$ a unit entry outside $R,D$, and put $G=2e'$ at a different such entry. Set $T=D-L-G$. The displayed denominator estimate in [individual §2](individual.md) at radix 2 has $B=q^2,\ Q=1$ and $\alpha\ge\log_2(7/4)>1/(1+q^2)$, so $\theta<0$. Yet $u_L\le1/3,\ u_T\le3$ and (3) with $B=3$ gives a constant loss. This compares the displayed estimates on this decomposition. Other estimates and other decompositions are possible.

[eto]: https://hexagonmath.org/pdf/2612.04265v2#page=8
[aac]: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/Framework/TensorValuations/LabelSpaceGeometry/FlatProdSum.lean#L144-L159
[atg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=27
