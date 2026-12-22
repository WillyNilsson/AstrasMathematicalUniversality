# An integer-sum test for a common row

[Statement](short.md) · [Second half of proof](shortsigns.md) · [Checks](shortchecks.md)

## 1 · Setup and selection lemma

Index rows by a finite nonempty set $X_0$ and assign each row a vector $u_x\in\mathbb Z^s$. For $T\subseteq X_0$ and nonnegative integer $B$, let

$$
 \Sigma_B(T)=\left\{\sum_{x\in T}n_x u_x:\ n_x\in\mathbb Z,\ \sum_{x\in T}|n_x|\le B\right\}.
$$

Repeated vectors cause no problem since the **rows** are the elements counted in $T$. Fix $0<\delta\le1$ and integers $b,L$ with $1\le L\le b/2$. Suppose

$$
 |\Sigma_{2^b}(X_0)|<2^{Lb/2}.
$$

Then there is a nonempty $X\subseteq X_0$, $|X|\ge\delta^L|X_0|$, such that for every $T\subseteq X$ with $|T|\ge\delta|X|$ and **every** $x\in X$ there is some $1\le j\le 2^b$ with $ju_x\in\Sigma_{2^b}(T)$.

**Proof.** Begin with $X_0$. On failure at step $i$ there is such a $T$ and an $x$ for which no multiple in the stated range is supplied. Take $X_{i+1}=T$. Put $B=2^{b-i-1}$. The translates

$$
 j u_x+\Sigma_B(T),\qquad 0\le j<B
$$

are disjoint. A collision with different $j$ would give an excluded positive multiple in $\Sigma_{2B}(T)$. Each translate lies in $\Sigma_{2B}(X_i)$. Thus each failure costs a factor of at least $B\ge2^{b-L}\ge2^{b/2}$ in the count of sums at the decreasing scales. After $L$ failures even the zero sum in the last set would contradict the hypothesis. Every step retains at least a fraction $\delta$ of the rows. This proves the lemma.

## 2 · Data from the actual matrices

As in [the coefficient bound](walshcost.md), read the entries with both pairs equal. The assumption becomes

$$
 1=\sum_{\nu=1}^m a_\nu(x)b_\nu(y)H_\nu(x,y)+M z_{xy}+l_{xy}.
$$

Each $H_\nu$ is an independent row and column permutation of the order-$N$ Walsh matrix. The two horizontal multipliers are combined into $a_\nu$, putting zero where their input letters disagree. Likewise for $b_\nu$. For a label with any two vertical maps having arbitrary real coefficients times permutations, the same expression applies. Only the horizontal coefficients are used in the next count.

Take $D=2^{2Kn}$ and

$$
 u_x=D(1,a_1(x),\ldots,a_m(x)).
$$

These have integer entries bounded in absolute value by $2^{4Kn}$. The common denominator here uses the **dyadic** hypothesis. The first coordinate is constant and positive. Therefore

$$
 |\Sigma_{2^b}(X_0)|\le 2^{s(4Kn+b+2)}.
$$

## 3 · Constants

Suppose for contradiction that $n>128(K+1)s^3(1+\log_2 s)$. Put

$$
 C=s!,\quad \delta=\frac{1}{2^{m+1}(C+1)},\quad
 b=\left\lfloor\frac n{2s}\right\rfloor,\quad
 L=32(K+1)s^2,\quad R=2^b .
$$

Since $s\ge2$, $n/(4s)\le b\le n/(2s)$ and $L\le b/2$. We have

$$
 s(4Kn+b+2)<4(K+1)sn\le Lb/2.
$$

The selection lemma applies. For its output $X$,

$$
 \log_2|X|\ge n-L\log_2(1/\delta)>n/2,\qquad |X|>4C^2.
$$

Indeed $\log_2 C\le s\log_2 s$ and $\log_2(1/\delta)\le2s(1+\log_2 s)$. We will also use

$$
 2 C R^s\le2^n\le M,\qquad C R\,2^{-n}\le1/2.
$$

The first follows from $bs\le n/2$ and $1+\log_2 C\le n/2$. The second follows from the first inequality on the left and $R\le R^s$. Continue with [the simultaneous arithmetic step](shortsigns.md).
