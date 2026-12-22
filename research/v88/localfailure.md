# V88 · The sharp pair cannot be ordered one prime at a time

[Matched comparison](matched.md) · [Definition of the pair](factorial.md)

Fix any $q>0$ and integer $C\ge1$. Consider the rational inputs
$$
 a=1,\quad b=3^k-1,\quad c=3^k,\qquad k\ge1.
$$
Use the actual matrices of the four-by-four test. For a finite prime $p$ let $\mathcal L_p$ denote its own contribution to (18), in the rational normalization. Then
$$
 \frac{\mathcal L_3(L)-\mathcal L_3(R_C)}{4\lambda m}
 \ \ge\ \frac{3k-\operatorname{ord}_3 C}{4}\log3
           -q\left(\log3+\frac{1}{2\log4}\right).
\tag{28}
$$
In particular the reverse sign from (22) occurs with unbounded difference, even after the indicated normalization. This is unconditional and holds also for coefficients strictly above the sharp threshold.

**Calculation.** At 3 the determinant factors $m_j^3s_j$ are
$$
 2c-1,\qquad (c-1)^3(c+1),\qquad c^3(c-2).
$$
Only the third cut contributes. Its Smith orders at 3 are $0,k,k,k$. Indeed the central block has a unit entry and determinant of order $k$, and the outer entries have order $k$. The determinant column has order $3k$.

For the third cut let $Z_n=W_3-U_{n,3}$ at 3 only. Then
$$
 0\le \frac{1}{g}\sum_{n<B}\ell_n Z_n
 \le \log 3\log 4+\frac4{3^2-1}.
$$
The first two increments have total weight $\log3$ and $\log(4/A)\le\log4$. For the rest use the factorial tail in [the local bound](ladderchecks.md). Rounding the cumulative weights down **reduces** the sum against $Z_n$, since these differences decrease to zero. Divide by $4\lambda m$ and substitute $\gamma=4\lambda q/(g\log4)$ to get (28). This proof needs no estimate at the other primes. At any fixed number field the same estimate holds for the sum over the places above 3 on these base-changed inputs. Their absolute values on rational entries are unchanged and their weights sum to one. The determinant column there may also be taken to be the original rational determinant.

The row presentations preserve the local terms and equalize the infinite ones. In any proposed placewise proof of (27) the contribution at 3 eventually has the wrong sign. Taking common tensor powers or adjoining the same auxiliary tensor to both sides cannot remove it. More quantitatively, even if an extra object is allowed on one side, a repair with no exchange between primes must cover a deficit at 3 of at least $4\lambda m$ times the positive lower bound in (28). Uniformly bounded cost per copy of the input determinant is insufficient.

This rules out one mechanism for deriving the estimate. It does **not** preclude global product arguments, additional arithmetic constraints on the inputs, or trading quantities between places. The comparison is an aggregate arithmetic statement even when all infinite terms cancel exactly.
