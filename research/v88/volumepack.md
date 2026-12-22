# Putting several columns into one coefficient

[Statement](volume.md) · [Lower bound](volumeproof.md) · [Checks](volumechecks.md)

## 1 · A general two-index operation

Take any integer array $R$ with maximum absolute entry at most $2^h$, where $h\ge0$ is an integer. Two of its indices are $x,y$. The desired operation multiplies each entry by $M(x,y)$ for a **real** table with $|M(x,y)|\le1$. Write $N$ for the number of columns $y$. For integer $k,t\ge1$ this operation is realizable up to the two errors with

$$
 \lceil N/t\rceil\text{ terms of height at most }(2k+h+1)t.
$$

Only the two specified diagonal legs need to change. The same choice works on every slice of the other indices. No structure is assumed on the sign or rank of $M$.

Partition the columns into groups of size at most $t$. Within one group give its columns distinct indices $j=0,\dots,t-1$, padding with zeros if necessary. Put $d=k+h+1$, $L=k+d$. Use one term for this group, with local factors

$$
 u_j(x)=\lfloor 2^d M(x,y_j)\rfloor,\quad
 a(x)=2^{-d}\sum_{l=0}^{t-1}u_l(x)2^{-Ll},\qquad b(y_j)=2^{Lj}.
$$

Set $b$ to zero outside the group. The $u_l$ are integers of absolute value at most $2^d$. Thus $|a|\le2$, with denominator at most $2^{d+L(t-1)}\le2^{Lt}$, and $b$ is integral of size at most $2^{Lt}$. The term is dyadic at the stated height.

In $a(x)b(y_j)$ the contributions with $l<j$ are multiples of $2^k$ because $L-d=k$. At $l=j$ the rounding error is less than $2^{-d}$. The later indices cost at most $\sum_{u\ge1}2^{-Lu}\le 2^{1-L}\le2^{-d}$. Hence

$$
 M(x,y)=\sum_s a_s(x)b_s(y)+2^k z+e,\qquad z\in\mathbb Z,\quad |e|\le 2^{-k-h}.
$$

Multiplying by the integral array $R$ preserves the first error as a multiple of $2^k$ and increases the real error to at most $2^{-k}$. This proves the claimed operation.

## 2 · Two applications

For $T_\kappa^{\otimes n}$ use the first and third indices. On the equal pairs the coefficient is $C_{xy}=\kappa^{|x\cap y|}$ as in [the proof](volumeproof.md). Set $M(x,y)=1/C_{xy}$ and $h=bn$. The product gives the full crossing. Away from the equal pairs both sides are zero.

For $(W'_2)^{\otimes n}$ use the **first and second** indices, with $M(x,y)=[x=y]$ and $h=n$. If the horizontal letters agree, every nonzero source entry on those letters agrees with the target. Otherwise the target is zero. This uses all four indices of the tensor, even though only two legs carry multipliers.

## 3 · Constants

Let $L=2k+h+1$. If $H\ge L$, choose $t=\lfloor H/L\rfloor\ge H/(2L)$. The number of terms is at most $1+2NL/H$. For the sign and pair examples $L\le4k$ when $k\ge n$. For the other coefficients the high-precision hypothesis also gives $L\le4k$. Since $H\ge k$, this is at most $1+16Nk/(k+H)\le17B$.

When $H<L$ in the sign and pair examples, use $N$ exact terms. Both tables $M$ have only entries $0,1,-1$. Select one column of $M$ at a time, of height zero. Now $k+H<5k$, so $N\le5B$. This last argument is not used for general $\kappa$.

For example, at $n=k=10$ and $H=310$ on $W'_2$ this construction groups ten columns per term and uses 103 terms. The lower bound is an order estimate. It does not assert that 103 is the optimum.
