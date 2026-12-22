# V88 · From a forbidden approximation to an exact unit reading

[Statement](unitrow.md) · [Fields](unitrowfield.md) · [Formal scope](unitrowchecks.md)

## 1 · A finite alternative

Let $u$ be any integer array, $N=q^4$, $D=D(q)$, $R=8q^{11}$. Suppose $I_R(u)$ is proper. Choose an integer $p\ge2$ dividing every generating reading, allowing the zero ideal. For $t=\lfloor p/2\rfloor/p$ we have $|1-2t|\le1/3$. Every Euclidean dual vector of the additive subgroup $\mathbb R u+\mathbb Z^N$ is an integer row killing $u$. Indeed use the standard basis vectors and then all real multiples of $u$. The dual vectors of length at most $R$ consequently have integral products with $tD$.

Apply [the Euclidean effective Kronecker theorem in the pinned AAC library][torus] with parameter $N/R$. The distance to the subgroup is at most $N^3/R=q/8$. Reduce the coefficient modulo one, using integrality of $u$, then approximate the fractional part by $c\in[0,1]\cap\mathbb Q$. This yields $z\in\mathbb Z^N$ with
$$
 \|tD-cu-z\|_2<q/6,\qquad
 \|D-2cu-2z\|_2<2q/3,
$$
where the second estimate uses $\|D\|_2=q$. The coefficient cannot be zero since on each of the $q^2$ matching entries the distance of 1 from an even integer is at least one.

Now assume (Err). In [tolerance §2, equation (3)](tolerance.md) take $T=2cu$, $G=2z$, $L=D-T-G$. Then $u_L<2/3$, $u_T\le2H(u)/q$ and $e^{-B(u)}u_T\le1/6<(1-u_L)/2$. As $F(T)=F(u)$, this gives
$$
 d(u)\le\Delta(1+\log(12 B(u))).
$$
Hence a larger deficit forces $I_R(u)=\mathbb Z$. The argument uses the norm of the **whole** dual vector. The exponent 11 comes from $N^3/q$ and is a sufficient bound.

## 2 · Combining small readings

For arbitrary integer $D$ and radius $R$, put $M=R\|D\|_2$. If the short readings generate the unit ideal, choose a positive one $m$ and a corresponding row $v$. Negation is allowed. Then $1\le m\le M$. In $\mathbb Z/m$ the short readings generate every residue. A shortest sum for the residue of 1 has length $n<m$, since otherwise two partial sums starting with zero agree. This includes $m=1$, with the empty sum.

Let $b$ be the sum of those rows and $z=b\cdot D$. Then $k=(1-z)/m$ is integral and
$$
 |k|\le(1+nM)/m\le M,\qquad
 \|b+kv\|_2\le2MR .
$$
This row kills $u$ and reads exactly one. Taking $M=qR$ proves (21). The Lean argument uses stabilization of reachable sets instead of choosing a shortest word.

## 3 · Why the quadratic cost can occur

Fix $q\ge2$ and an even integer $B\ge2q$. Set $A=qB-1$, choose distinct nonmatching coordinates $x,y$ and put
$$
 u=D+A e_x+(AB+2)e_y .
$$
A row of diagonal sum $A$, evenly distributed to within one across the $q^2$ matching positions, with entry $-1$ at $x$ and all other entries zero, kills $u$. Its squared norm is at most $A^2/q^2+q^2+1\le4B^2$. A second row has 2 at one matching position and $B,-1$ at $x,y$ respectively. It kills $u$ and has squared norm $B^2+5\le4B^2$. Their readings $A,2$ are coprime.

For **any** unit reading write $j=h_x,\ k=h_y$. The equation
$$
 1+Aj+(AB+2)k=0
$$
implies $1+2k$ is an odd multiple of $A$, hence $2|k|\ge A-1$. The same equation gives $|j|\ge B|k|$, as $2|k|\ge1$. Thus for $R=2B$,
$$
 H(h)\ge B(A-1)/2\ge q R^2/16 .
$$
This matches the order of §2 on this family. It tests the step from a bounded set generating the unit ideal to a **single** row. It says nothing about optimal exponents in (21) under a geometric discount.

## 4 · Why height still enters

For the rank-one example of [ascentrows §3](ascentrows.md), $u_{ij}=2^{k(q^2-1+i-j)}$ in the two-wire flattening, $I_R(u)=0$ whenever $2^k>q^2R$. But $I_\infty(u)=\mathbb Z$. Subtract $2^{k(q^2-1)}$ times the coordinate at $(0,q^2-1)$ from any matching coordinate. This kills $u$ and returns 1 on $D$. Thus even a zero-price array can separate unrestricted from bounded readings at a given size if the original entries are large enough.

[torus]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/GeometryOfNumbers/Transference.lean#L85-L91
