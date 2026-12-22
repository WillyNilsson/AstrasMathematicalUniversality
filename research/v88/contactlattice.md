# V88 · Simultaneous local construction

[Profile theorem](contacts.md) · [How to complete the list](contactfull.md)

**Hand proof for review.** Fix finitely many places of $K$ with targets $z_v\in\mathbb P^1(K_v)$ that are roots of the respective forms $F_{i(v)}$. Give each such place a positive real weight $\xi_v$ with $\sum\xi_v=2$. Assume $\sum_{z_v=P}\xi_v\le1$ for each $P\in\mathbb P^1(K)$. At finitely many other places prescribe arbitrary nonempty open sets of directions. At all unweighted places set $\xi_v=0$.

For unbounded positive integers $k$ one can attain $h(P_k)=k+O(1)$ and $e_{i(v),v}(P_k)=k\xi_v+O(1)$ with all open constraints. The constants may depend on the fixed data. No abc input is used.

* At a weighted finite place take an integral basis of linear forms $\ell_v,r_v$ with $\ker\ell_v=z_v$. Impose $\ell_v(x)=0\bmod\mathfrak p_v^{m_v}$ on $x\in\mathcal O_K^2$, $m_v=\lfloor k\xi_v/b_v\rfloor$. The nested lattices $\Lambda_k$ have index $\prod(N\mathfrak p_v)^{m_v}$ by the Chinese remainder theorem. At each archimedean place put $E_{k,v}=\operatorname{diag}(\exp(k\xi_v/n_v),1)B_v$ for a fixed invertible matrix taking the target to the second axis, identity at inactive places. The real $2d$-dimensional lattices $e^{-k}E_k\Lambda_k$ have covolume bounded above and below by positive constants. Complex determinants contribute squared moduli.
* Two $K$-independent members of $\Lambda_k$ have determinant divisible by every prescribed prime power. Its absolute norm is at least the index. Comparing with the transformed archimedean determinants shows the product of their scaled lengths is bounded below. If the shortest scaled length tended to zero, consecutive minimizers would eventually be collinear over $K$, since the lattices are nested and the previous scaled norm is at most $e$ times the next one.
* On a fixed $K$-line $P$ write $x=sx_0$ with $x_0$ fixed integral. At each weighted finite place where $P\ne z_v$, the order of $s$ is at least $m_v-O_P(1)$. Elsewhere its denominator divides the coordinate ideal of $x_0$. The norm of $s$ and the expansion at every distinct archimedean target give scaled length at least $c_P\exp(k(1-\sum_{z_v=P}\xi_v))$. This contradicts collapse. Hence infinitely many normalized lattices have a uniform positive lower bound on shortest length.
* These lattices have bounded covering radius, also for sublattices of bounded index. Their Voronoi cells have bounded volume and contain a fixed ball, so convexity bounds their radius. At weighted finite places impose $r_v(x)=1\bmod\mathfrak p_v$ and $\ell_v(x)=\pi_v^{m_v}\bmod\mathfrak p_v^{m_v+1}$ with a local uniformizer $\pi_v$. At other specified finite places impose fixed primitive congruences. This gives a coset of bounded index. Use the covering radius to meet fixed open cones at infinity in scaled coordinates, with lengths bounded above and away from zero in every component and both coordinates nonzero and bounded away from zero at active places. A sufficiently large fixed dilation of a ball inside the cones suffices.
* Take a second member $y$ of $\Lambda_k$ of bounded scaled length independent of $x$, using a disjoint cone of directions at one archimedean place. The absolute norm of $\det(x,y)$ is at most a constant times the index. Away from the prescribed primes the content ideal of $x$ divides the determinant. At the prescribed primes $x$ is primitive. Its content therefore has bounded norm. The archimedean coordinate maxima have logarithm $k+O(1)$, giving the asserted height. Simplicity of the roots gives the asserted contacts by the two coordinate ratios.

The equality case of the line cap is allowed. Omitting it would allow both units of weight to be put at the same rational point, contradicting (2) for its linear form.

## Details of the estimates

Use a Euclidean norm on the real Minkowski space and write $L_k(x)=e^{-k}\|E_k x\|$. All changes from this norm to a fixed product maximum cost bounded factors. Write $a=\sum_{v\mid\infty}\xi_v$, $b=2-a$ and $I_k=[\mathcal O_K^2:\Lambda_k]$. Then
$$
 \log I_k=dkb+O(1),\qquad
 \log|\det_{\mathbb R} E_k|=dka+O(1).
$$
For each finite determinant bound one uses the local unit determinant of the basis $\ell_v,r_v$. For the archimedean bound apply $E_{k,v}$ to both columns and take the product, raising complex factors to the second power. This gives
$$
 I_k\le |N_{K/\mathbb Q}\det(x,y)|
 \le C e^{-dka} (e^{2k}L_k(x)L_k(y))^d
 \qquad(\det(x,y)\ne0).
$$
In particular the lower bound on $L_k(x)L_k(y)$ is uniform. If $x_k$ and $x_{k+1}$ are minimizers then $L_k(x_{k+1})\le e L_{k+1}(x_{k+1})$ because the diagonal expansion alone changes. This justifies using a bound inside one lattice for two consecutive indices.

On $P=Kx_0$ let $a_P,b_P$ be the weights at its matching infinite and finite places. For $s x_0\in\Lambda_k\setminus\{0\}$ we have
$$
 \log|N_{K/\mathbb Q}s|\ge dk(b-b_P)-O_P(1),\qquad
 \log \|E_k(sx_0)\|
 \ge \tfrac1d \log|N_{K/\mathbb Q}s|+k(a-a_P)-O_P(1).
$$
In the second inequality bound the maximum by the weighted geometric mean of the archimedean norms. At a nonmatching target the first transformed component of $x_0$ before expansion is nonzero. These inequalities give the claimed lower bound, even though its constant need not be uniform in $P$. The recurrence step needs only one fixed line at a time.

The extra congruences at a weighted place increase the local index by $(N\mathfrak p_v)^2$, a fixed number. For sufficiently large $k$ one has $m_v\ge1$. Integer representatives of local residue classes exist by reduction, even if the target or uniformizer lives only in the completion. For the covering argument, a convex cell in dimension $2d$ containing a ball of radius $\rho$ and a point at distance $R$ contains the cone from the point to a central $(2d-1)$-disc of radius $\rho$ perpendicular to that radius vector. Its volume bounds $R$ from above. Pick scaled archimedean open sets with compact closure within the desired cones before dilation. At active places both scaled components then have magnitudes between positive constants. Undoing the expansion, the first-to-second ratio has absolute value comparable to $\exp(-k\xi_v/n_v)$. At active finite places the corresponding ratio has order exactly $m_v$. A form at its simple projective root is a local coordinate times a nonvanishing factor. This supplies the contact errors at both kinds of place.

If $\mathfrak c$ is the common coordinate ideal of $x$, the finite contribution to $h([x])$ is $-d^{-1}\log N\mathfrak c$. The two independent columns give $N\mathfrak c\le |N\det(x,y)|/I_k=O(1)$ as above. No globally primitive lift or principal ideal choice was used.
