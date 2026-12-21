# V88 · What Lean checks about the single-prime implication

**Status.** RETAINKERNEL-088. The formal theorem is [Retain.monotone](lean/V88/TwoError.lean), using the explicit data there. See also [Retain.quantitative](lean/V88/Retention.lean) for the numerical coefficient. These modules are in the joint V88 audit. They use a small abstract interface. This note spells out the remaining hand translation from [retention](retention.md) and [the two-error relation](carries.md).

## 1 · The power test

An array with all leg coordinates grouped into one index type $I$ is a function $I\to\mathbb Z$. The geometric **placement** stays fixed in the external cost functions, including all its legs. A power is indexed by ordered words $\operatorname{Fin}(n)\to I$. [Costs](lean/V88/Tilt.lean) has a function $r$ on these integral arrays, and a cost on each power format. It assumes nonnegativity on the base, zero, sum and integer scalar inequalities on powers, and an upper bound on the cost of each ordered product of two letters. The latter follows from exact products. There is no assumption about the cost of the whole truncated expansion.

[PowerTest](lean/V88/Retention.lean) at $X\ne0$ with log bound $L$ asks that for every $0\le c<r(X)$ and $a>L$, eventually at every length $m$, every approximation with precision $b\log p\ge ma$ costs strictly more than $c^m$. To see why [retention (1)](retention.md) implies this, if necessary increase $c$ to a strictly positive number still below $r(X)$. Failure at unbounded lengths supplies a sequence with gap $\log(r(X)/c)>0$ but limsup precision at least $a$. Conversely given a common strictly positive gap, take $c=r(X)e^{-\gamma}$. The eventual condition bounds the limsup by every $a>L$. This check is for each fixed $X$ on every relevant format, with the appropriate power costs there.

[Collect](lean/V88/Collect.lean) proves two separate identities. The selected sum retains the claimed divisibility in its original form. Its second expansion has one integer scalar multiplying each ordered product from an upward closed set. [Tilt](lean/V88/Tilt.lean) then bounds it by
$$
 \left(\frac{r(X)+zr(B)}{z^t}\right)^m.
$$
[Retention](lean/V88/Retention.lean) performs the floor, strict gap and limit argument for the coefficient $z$ with $z>1$. It only requires $p>1$ and thus also covers composite bases with the corresponding power test. The simultaneous-prime statement of retention is a separate hand deduction.

## 2 · Two integer arrays

At each power length $n$ let $S$ now denote the **whole** demanded power, let $A/2^h$ be its principal approximation and $2^c Z$ its high error. The symbols $c,h$ here are total exponents. The arrays of [Covers](lean/V88/Covers.lean) are
$$
 X_-=2^h(S-2^c Z)-A,\qquad X_+=2^{h+c}Z+A .
$$
Each has one congruence with $\pm A$. Their sum is $2^h S$. If $\log\|X_\pm\|_1$ is at most $(1-d)$ times the respective log modulus on nonzero arrays, $d>0$, then
$$
 (2^d-1)r(S)\le4r(A).
$$
This formulation applies the retained-fraction bound to the two small differences themselves. It avoids an extra triangle inequality in [carries §1](carries.md). The base-array hypotheses in [Covers](lean/V88/Covers.lean) include positivity away from zero, the zero rule, equality under nonzero integer scaling, subadditivity, nonnegative log heights off zero and the prime-2 power test.

[Carry](lean/V88/Carry.lean) checks both smallness bounds with $d=1/b$ from
$$
 n\le h,\quad h+c\le bn,\quad (k+2)n\le c,\quad
 \|S\|_1\le 2^{kn},\qquad \|X_-\|_1\le2^{h-n}
$$
for $n\ge1$ and positive integer $b$. There is no numerator bound.

## 3 · Interpreting the asymptotic data

To use [Data](lean/V88/TwoError.lean) for nonzero integral demand $S_0$ and supply $T_0$, take $s=R(S_0)$ and $t=R(T_0)$. For any $u>t$ choose $\epsilon>0$ with $2^\epsilon t\le u$. Set $S=S_0^{\otimes n}$. Choose an integer $k$ so $2^k$ bounds both the original entry count and the original absolute sum. Demand total precision $c=(k+2)n$ in the two-error relation. Clear the dyadic principal part by $2^h$ with $h\ge n$ bounded linearly in $n$. This is possible since every local matrix entry has denominator at most $2^{Kn}$ on a fixed number of legs, all powers of two. Use $b$ large enough for $h+c\le bn$. Each low error is at most $2^{-c}$ in absolute value, so $\|X_-\|_1\le 2^{kn+h-c}\le2^{h-n}$. Ordinary sums and restriction monotonicity give $R(A)\le 2^{\epsilon n}t^n\le u^n$. This verifies the data for arbitrarily large $n$. No uniform bound on $b$ as $u\downarrow t$ is required.

The Lean conclusion is $s\le t$. Its proof uses the fixed positive factor $2^{1/b}-1$ at the chosen slack. It does not import an arithmetic axiom attributed to either source. It does not verify the full definition-level instantiation in this note, the arbitrary-denominator variant or binary extraction.
