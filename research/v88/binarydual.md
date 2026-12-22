# V88 · Three bits for every binary lift of the crossing wires

**Status.** Hand theorem for review. This generalizes [the calculation on $W'_2$](fusion.md) to the entire binary case of [Eto v2, Theorem 7.13][eto], as a **lower bound**. The modular theorem already gives four bits. We use only preflat geometry. No hypothesis that the functional respects reduction, an arithmetic preorder, or any size inequality is made. The proof also explains a role for reduction in guaranteeing the existence of an infinite family of rational auxiliary tensors.

## 1 · Statement

Use [the four terminals and bit units](transverse.md). A four-leg tensor $T$ has horizontal alphabets of size $q$ and vertical alphabets of size two. Use $i,j$ for the horizontal indices and $k,l$ for the vertical indices. Write
$$
 (T_{ij})_{lk}=T_{ijkl},\qquad \mathbf T_{(i,l),(j,k)}=T_{ijkl}.
$$
Thus $\mathbf T$ is the matrix acting on the horizontal and vertical spaces together. The tensor of two independent crossing wires has $\mathbf T=I$.

**Theorem.** Suppose $\mathbf T$ is rational and reduces to $I$ modulo some prime $p$, meaning that all denominators may be taken prime to $p$ and each entry has the specified residue. Then for **every** rational preflat and every $R>0$,
$$
 \boxed{F_R(T)\ \ge\ 2R+\log_2 q .}
\tag{1}
$$
In particular at the square with $q=2$, every integral lift of $X_2$ modulo two has value between **3 and 4 bits**, improving the rank bound $2\sqrt2$ from [Eto Remark 7.14][example]. The gap to four remains open here.

More generally (1) holds if the following rational iteration is defined indefinitely. In each step take the **ordinary inverse of the whole matrix**, then transpose **each vertical block** without interchanging blocks,
$$
 T_1=T,\qquad (T_{r+1})_{ij}
     =\big((\mathbf T_r^{-1})_{ij}\big)^{\mathsf t}.
\tag{2}
$$
The congruence in the theorem suffices since an identity matrix modulo $p$ has unit determinant in the localization, its inverse still reduces to the identity and the block transpose fixes that reduction. The inverse of a blockwise transpose need not be the blockwise transpose of the inverse. The argument does not assume these operations commute.

## 2 · Products and a common two-slot vector

Take horizontal products $P_m=T_1\star\cdots\star T_m$ as in [transverse (3)](transverse.md), with $P_0$ the identity on the horizontal alphabet alone. These act on $H\otimes V_1\otimes\cdots\otimes V_m$ with $H=\mathbb Q^q$ and all $V_r=\mathbb Q^2$. The full matrix is a product of the individual full matrices, each acting on $H$ and its own vertical factor, hence is invertible.

Between consecutive vertical slots use $\Omega_r=e_0\otimes e_0+e_1\otimes e_1$. For any two vertical matrices $A,B$, $(A\otimes B)\Omega_r$ is the vector with coefficient matrix $AB^{\mathsf t}$. Thus
$$
 (T_r\star T_{r+1})_{ij}\Omega_r
  =\delta_{ij}\Omega_r
\tag{3}
$$
by multiplication of $\mathbf T_r$ with its ordinary inverse. The identity is on the **whole** horizontal system, with the same $i,j$ used when forming the product. No commutation of adjacent operations is being used.

Let $I_m$ be the sum of all subspaces obtained by inserting $\Omega_r$ at two consecutive slots of the $m$-fold vertical space, allowing arbitrary other slots. By (3) every block of $P_m$ preserves $I_m$. Write $V^{[m]}$ for the quotient and $S_m$ for the induced four-leg tensor. In particular $S_1=T$. The full induced matrix is invertible since the original invertible map preserves the finite-dimensional subspace $H\otimes I_m$, hence maps that subspace onto itself.

## 3 · Why the two block sizes are $m$ and $m+2$

In alternate slots change basis by the matrix sending $e_0\mapsto e_1$ and $e_1\mapsto-e_0$. This carries each relation vector to $\pm(e_0\otimes e_1-e_1\otimes e_0)$. Thus the quotient just identifies two words under adjacent swaps of unlike bits. It has a basis indexed by the number of ones, of size $m+1$. There is no symmetrization denominator. In particular this description also works integrally.

For $m\ge1$ we have an exact sequence of vertical spaces
$$
 0\longrightarrow V^{[m-1]}
   \xrightarrow{\ \iota\ }V^{[m]}\otimes V_{m+1}
   \longrightarrow V^{[m+1]}\longrightarrow0.
\tag{4}
$$
The first map appends the common vector in slots $m,m+1$ and projects the first $m$ slots. It is well defined since all earlier relations are still relations. The second map imposes the last adjacent relation as well. Thus the image of the first map is exactly the kernel of the second, and the second is onto. The dimensions $m,2(m+1),m+2$ give injectivity. Explicitly the first map in the changed bases sends the class with $k$ ones to
$$
 \pm\big([k]\otimes e_1-[k+1]\otimes e_0\big).
$$
The block matrices of $S_m\star T_{m+1}$ on the middle space preserve the first subspace and act there by $S_{m-1}$, by (3). On the quotient they act by $S_{m+1}$. These are simultaneous blocks in common bases. In particular the **first** block is the earlier tensor, with the original variables and no transposition.

## 4 · Turn the blocks into a price inequality

Let $e_m=e(S_m)$, using (1) of [transverse](transverse.md). We have $e_0=2\log_2 q$. Every $e_m$ is nonnegative. Indeed move the horizontal index $i$ to $b'_R$ and $j$ to $b_R$ with two $q$-wires. The resulting two-site matrix has full rank $q(m+1)$ by §2. Hence
$$
 F_R(S_m)\ \ge\
  2R\log_2(q(m+1))-2\sqrt{R^2+1}\log_2 q .
$$
After subtracting $2R\log_2(m+1)$ and passing to infinity this proves the claim. In particular no reduction of arbitrary quotient coordinates needs to be defined.

Combine (4) and (5) of [transverse](transverse.md) with (4) here to get
$$
 2(m+1)e_m\ \ge\ m e_{m-1}+(m+2)e_{m+1}.
\tag{5}
$$
Thus the nonnegative sequence $(m+1)e_m$ is discretely concave, hence nondecreasing. This gives $2e_1\ge e_0=2\log_2 q$, proving (1). We first take the geometric limit for each **fixed** $m$, then use the unbounded sequence of scalar inequalities. No estimate uniform in the degree, heights of the inverses or number of tensor factors is needed.

## 5 · Finite depth, limitations and review

If only $\mathbf T_1,\ldots,\mathbf T_N$ are known to be invertible, (5) holds through $m=N-1$. Concavity on this interval gives
$$
 e_1\ge(1-1/N)\log_2 q.
$$
This criterion is purely rational linear algebra. A shared prime giving the identity residue supplies every depth at once. The proof uses that every lower-dimensional block in (4) is an actual common subspace for the product entries. An isolated rank estimate on each original flattening does not supply these extra products.

The same numerical obstruction as in [fusion §4](fusion.md) applies. The sequence $e_m=2(\log_2 q)/(m+1)$ meets every inequality (5). To reach maximality by this approach one needs a further restriction on the sequence or additional tests. This is not an example of a preflat. The proof gives no answer to the universal modularity or Liouville questions.

[eto]: https://hexagonmath.org/pdf/2612.04265v2#page=35
[example]: https://hexagonmath.org/pdf/2612.04265v2#page=36
