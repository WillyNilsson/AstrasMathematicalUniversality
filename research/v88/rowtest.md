# V88 · An exact global test of what can be read integrally

[Full records](record.md) · [Sharp score example](alphabetchecks.md) · [Local comparison](readall.md)

**Status.** Hand theorem on two sites using only the ordinary local matrix operations. It applies to any comparison with the calibrated point-map and sum rules. No appeal to the product inequality or to selection is needed. The construction keeps the two infinite-place prices identical, including at a real place.

## 1 · One comparison, all prime ideals

Let $M,B$ be integral matrices over a number field $K$, with the same columns, $M\ne0$, and rows of $B$ contained in the **field** span of rows of $M$. Write $\Lambda_M,\Lambda_B$ for their modules of rows over the ring $O$ of integers. Choose an integer $D\ge1$ with $D\Lambda_B\subseteq\Lambda_M$. Only a common denominator for the field expansion is needed. Choose integers $c_1,\ldots,c_4$ with $\sum c_i^2=D^2-1$ by the four-square theorem. At any distance $d>0$ form two row stacks
$$
 V=[M;B;c_1B;c_2B;c_3B;c_4B],\qquad W=[M;DB].
$$
Then for the ordinary total margin of [reconstruction](reconstruction.md),
$$
 \boxed{A_d(V)\ge A_d(W),\qquad A_d(V)=A_d(W)
   \ \Longleftrightarrow\ B=L M\text{ for some matrix }L\text{ over }O.}
\tag{1}
$$
This is an exact arithmetic implication of a scalar equality. If the field span fails, there is already a rank obstruction and no choice of $D$ as above. With full column rank, both stacks are of known geometry and the field-span condition is automatic.

Indeed, both global values are $d\log r$ for $r=\operatorname{rank} M$. At every infinite place the vector $(1,c_1,\ldots,c_4)/D$ has unit length. The corresponding isometry on the $DB$ block takes $W$ to $V$ and its adjoint takes $V$ to $W$. Every individual price agrees in the two directions. At each finite place, the row modules of the two stacks are the localizations of $\Lambda_M+\Lambda_B$ and $\Lambda_M$. Strict containment gives strictly higher price by the sorted Smith exponents, as proved in [alphabetchecks §1](alphabetchecks.md). Equal modules supply both integral point maps. Thus all summands of the margin difference are nonnegative, and only primes over $D$ can contribute. Vanishing means that the finite torsion module $Q=(\Lambda_M+\Lambda_B)/\Lambda_M$ localizes to zero at every prime ideal, which is equivalent to $Q=0$. This last equivalence needs no principal ideal assumption. Choose a preimage separately for every row of $B$ to obtain $L$.

For example with $K=\mathbb Q$, $M=(2)$, $B=(1)$, $D=2$ and $c=(1,1,1,0)$ both stacks have Euclidean length $\sqrt8$ and rank one. The margin difference is $\lambda\log2$ at **every** $d>0$. With $B=(2)$ and the same $D$ the difference is zero.

## 2 · The size and structure of the obstruction

One gets the actual size of the finite module from the large-distance limit,
$$
 \boxed{\quad\lim_{d\to\infty}\big(A_d(V)-A_d(W)\big)
         =\frac{\lambda}{r[K:\mathbb Q]}\log\#Q.\quad}
\tag{2}
$$
At a finite place let $a_1,\ldots,a_r$ be the nonzero Smith entries. The two-point value is
$$
 d\log\sum_{j=1}^r |a_j|_v^{\lambda/d}
  =d\log r +\frac{\lambda}{r}\sum_j\log |a_j|_v+O(d^{-1}).
$$
Taking the difference cancels the leading terms. The difference of the sums of valuations is the local length of $Q$, with positive sign for $W$ minus $V$. For a uniformizer $\varpi_v$ the normalization gives $-n_v\log|\varpi_v|_v=\log\#(O/\mathfrak p_v)/[K:\mathbb Q]$. Sum on the finite support of $Q$.

Replacing $B$ by $bB$, $b\in O$, gives $\#(bQ)$ with the same $D$. Fix a prime ideal over $D$. By the Chinese remainder theorem choose $b$ with valuation $j$ at that prime and a unit at all other primes over $D$. For $j=1,\ldots,\operatorname{ord}_{\mathfrak p}D$, successive differences of the log cardinalities divided by $\log\#(O/\mathfrak p)$ give the number of cyclic summands of local length **at least** $j$. Together these tests recover the isomorphism class of $Q$, including at split primes. The quotients are local elementary-divisor data. This does not produce a preferred choice of the rows of $L$.

## 3 · Why test relations between readings?

The separate price of a matrix forgets its actual module of rows. For example $\operatorname{diag}(1,2)$ and $\operatorname{diag}(2,1)$ are related by row and column permutations and have identical prices everywhere. Only the first supplies $(1,0)$ by an integral row map. Keeping the same input labels in the stacked test detects this distinction.

In particular the extra lattice generator in [the parity example](alphabetchecks.md) is visible in an ordinary **global** comparison. This distinguishes the arithmetic content of two observations even after matching the geometry and all infinite prices. Using only rank or the price of each observation separately loses information about which report can be formed from another.
