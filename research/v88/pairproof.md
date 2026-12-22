# Two linear relations force a squared error

[Statement](pairpower.md) · [Lean map and diagnostics](pairchecks.md)

Use the maximum entry size on vectors and matrices, with a multiplicative valuation. Write it as $\|\cdot\|$. It is submultiplicative by the ultrametric inequality. Multiplication on either side by a square matrix $U$ with $\|U-I\|<1$ preserves size. Indeed $\|MU-M\|\le\|M\|\|U-I\|<\|M\|$ for $M\ne0$, and similarly on the left. In particular $U$ is invertible.

We assume the hypotheses of [§1](pairpower.md). Write the output as a family of vertical slices $U_{ij}$. Let $A,B$ be the two horizontal maps, $C$ the left vertical map and $D$ the fourth map written to act on the right. Every diagonal slice $U_{ii}$ is invertible, forcing both $C,D$ to be invertible. Conversely fixing two equal vertical output letters gives an invertible horizontal slice. This forces the square map $A$ to be invertible. The map $B$ can be rectangular.

## 1 · Selecting two horizontal inputs

Choose any tail index $w$ on the first site. Pull the two input rows $(0,w),(1,w)$ back through $A$ to independent rows $s,t$ on the output. Take two coordinate positions $i,j$ maximizing $|\Delta|$ for $\Delta=s_i t_j-s_j t_i$. By independence $\Delta\ne0$. Replace the rows by

$$
 x=\frac{t_j s-s_j t}{\Delta},\qquad y=\frac{-t_i s+s_i t}{\Delta}.
$$

Their values at $i,j$ form the identity. All their entries have size at most one by the maximum property. For any partner column $\ell$ on the second site,

$$
 \left\|\sum_k x_k U_{k\ell}-x_\ell I\right\|\le d
$$

and similarly for $y$. Use just partners $i,j$ and denote the resulting four slices by

$$
 \begin{pmatrix}U&V\\W&Z\end{pmatrix},\qquad
 \max(\|U-I\|,\|Z-I\|,\|V\|,\|W\|)\le d.
$$

The row $x$ is $as+bt$ and $y$ is $cs+et$, with $ae-bc\ne0$. There is no size constraint on these coefficients.

## 2 · Two common vertical frames

Prior to the change from $s,t$ to $x,y$, each partner gives two vertical matrices of the form $CF(P,Q)D,CG(P,Q)D$, where

$$
 F(P,Q)=\begin{pmatrix}2P&Q\\Q&0\end{pmatrix},\qquad
 G(P,Q)=\begin{pmatrix}0&P\\P&2Q\end{pmatrix}.
$$

Here $P,Q$ are the two matrix-valued contractions of the tail at $w$ against the two bit blocks of the partner's row in $B$. The same $C,D$ serve for both partners. This follows by expanding $W_2(x,y,k,l)=\delta_{xk}\delta_{yl}+\delta_{xl}\delta_{yk}$.

It is essential that one can retain **common** frames after changing horizontal rows. Put $S=\left(\begin{smallmatrix}a&c\\b&e\end{smallmatrix}\right)\otimes I_u$ and solve $P=aP'+cQ', Q=bP'+eQ'$ for the two matrices. Multiplication gives

$$
\begin{aligned}
 S F(P',Q') S^{\mathsf T}&=aF(P,Q)+bG(P,Q),\\
 S G(P',Q') S^{\mathsf T}&=cF(P,Q)+eG(P,Q).
\end{aligned}
$$

Replace $C,D$ by $CS,S^{\mathsf T}D$ simultaneously for both partners. In the new frames each of the pairs $(U,W),(V,Z)$ has the indicated form $(CFD,CGD)$ for some $P,Q$.

## 3 · Elimination with a factor of eight

With blocks of size $u$, set

$$
 E=\begin{pmatrix}0&I\\0&0\end{pmatrix},\quad
 L_0=E^{\mathsf T},\quad H_0=\begin{pmatrix}2I&0\\0&6I\end{pmatrix}.
$$

Multiply the displayed block matrices to obtain

$$
 EG+3GL_0=H_0F,\qquad 3EG+GL_0=F H_0.
$$

Neither equation requires $P$ to commute with $Q$. Define

$$
 N=CEC^{-1},\quad L=D^{-1}L_0D,\quad H=CH_0C^{-1},\quad J=D^{-1}H_0D.
$$

For each $(R,S')$ equal to $(U,W)$ or $(V,Z)$ the equations say

$$
 N S'+3S'L=HR,\qquad 3N S'+S'L=RJ.
$$

Take $m=\max(\|N\|,\|L\|)>0$. For $(U,W)$, since $U$ preserves size and $|3|\le1$, we get $\max(\|H\|,\|J\|)\le md$. For $(V,Z)$ the two right sides therefore have size at most $md^2$. Subtract the first equation from three times the second, and conversely. This bounds **both** $8NZ$ and $8ZL$ by $md^2$. Now $Z$ preserves size, so $|8|m\le md^2$. Cancel $m$.

This ends the proof. In particular, no extension of the valuation, simultaneous diagonalization, bound on the condition numbers of $C,D$, or assumption on the second horizontal row space was used.
