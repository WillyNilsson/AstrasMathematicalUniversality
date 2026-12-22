# V88 · Reading every local law with a full record at one site

[Main statement](record.md) · [Earlier joint recovery](reconstruction.md) · [One-place upper and lower bounds](recordproof.md)

## 1 · Recovery from a single prescribed sequence

Assume a valid comparison. For a one-entry $T=1$ the tensor $Y_m$ is the single column $(D_m^k,C_m^k)$. The global and all finite values are zero since the two entries are coprime. Its margin is
$$
 \frac{\lambda}{2}\log(D_m^{2k}+C_m^{2k}).
$$
Thus any one such test fixes the rate. Apply [record (5)](record.md) on any integral nonzero input to obtain $H$ and $A$. Scaling gives the whole margin on ground-field inputs.

For clarity, the last identification in [reconstruction §§3–4](reconstruction.md) works by applying the recovered margins to $\mathbf1\oplus aX$ and $\mathbf1\oplus paX$. The difference cancels everywhere except infinity and above $p$. Weak approximation isolates a selected place $v$, and the small-scalar response yields $\mathbb E\exp(P_v(X)/b_v)$ on a common padded support of positive width. Products of ground-field inputs now give every mixed moment, because **one price** is used on the product. Projection and the upper bounds put the variables in a compact box. Polynomial density, continuity in the coefficients and the Radon assumption recover the entire law at each place. The outermost arrays on which an actual margin is requested are still only $Y_m$.

## 2 · A direct one-place experiment

There is another recovery that avoids subtracting two terms growing with $m$. Let
$$
 G(\alpha,T)=[U;\alpha T],\qquad \alpha\in K^\times,
$$
with $T$ integral. Clear a common denominator in the stack when necessary. These tests are in the broader class with a full record. They have the same known geometry $u$ as before. At finite places where $|\alpha|_v\le1$ the price is exactly $u$. Its margin is finite and at least $A(U)=\lambda\log N/2$, by projection. For each target $v$ choose a sequence with
$$
 |\alpha|_v\to\infty,\qquad |\alpha|_w\to0\ (w\mid\infty,\ w\ne v),
 \qquad |\alpha|_w\le1\ (w\text{ finite},\ w\ne v).
\tag{1}
$$
Then the bounds in [recordproof (1)](recordproof.md) give
$$
 \boxed{\mathbb E P_v(T)=u_v+
 \lim_\alpha\left(\frac{A(G(\alpha,T))-A(U)}{n_v}
                              -\lambda\log|\alpha|_v\right).}
\tag{2}
$$
At $v$ the difference above the second block tends uniformly to zero. At each unwanted infinite place the difference above the first tends uniformly to zero, using the fixed upper bound on $T$. Elsewhere the difference above the first is identically zero. This argument needs no product inequality for $T$ and no equality between distinct witnesses.

Here is an explicit existence argument for (1) on an arbitrary number field.

* For a finite target take a positive power of its prime ideal that is principal, say $(a)=\mathfrak p^h$. Use $a^{-j}$ times a unit. The log absolute values at infinity of $a^{-j}$ have weighted mean $-j n_v\log|a|_v^{-1}<0$ by the product formula. Choose units making those logs all equal to this mean up to a bounded error, using a bounded fundamental region in Dirichlet's unit theorem. No other finite place sees a denominator.
* At an infinite target with at least two infinite places take powers of units chosen by the same lattice theorem. More explicitly take a vector of weighted sum zero, positive at $v$ and strictly negative at all other infinite places. Approximate $j$ times that vector to bounded error by a unit log vector for each $j$. For just one infinite place use positive integers tending to infinity.

## 3 · Why even the means suffice here

Use (2) also on block direct sums. At a fixed support with $b_v>0$ the difference between $\mathbb E P_v(\mathbf1\oplus aT)$ and zero is
$$
 b_v\,\mathbb E\log(1+|a|_v^{\lambda/b_v}\exp(P_v(T)/b_v)).
$$
Divide by $b_v|a|_v^{\lambda/b_v}$ and let $|a|_v\to0$. The exponential moment follows by bounded convergence. Scalar clearing and the mixed-moment argument of §1 then apply. Thus these broader full-record tests identify the local marginal data **even without assuming validity**. They cannot distinguish two geometries giving exactly those same local data unless further conditions bind geometry to them. Formula (5) of [record](record.md) supplies that connection in a valid comparison.

One may use a dummy distinguished record site throughout. Pad the other dimensions to powers of two, split them into individual binary legs at the same positions and pad the remaining row space as needed. Projection and inclusion in both directions preserve prices, and the graph is formed *after* padding. The ordinary part of each test is then priced by a collection of binary wires from one common point.
