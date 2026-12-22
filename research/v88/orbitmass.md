# V88 · How much choice of global geometry can a local law hide?

**Status.** Hand corollary of [field laws](fieldlaws.md). This is an obstruction, with no example asserted of a geometric functional having a nontrivial orbit.

Fix $H$ and a family of finite-place laws meeting [field laws (1)](fieldlaws.md). For any finite Galois $L/K$, fix a geometric extension $h$ of $H$, let $\Gamma=\operatorname{Gal}(L/K)$ and let $J$ be the stabilizer of $h$. A geometric extension is available by the scalar-extension construction discussed in [comparison §3](comparison.md). All extensions are conjugate by the ordinary version of [localorbit §4](localorbit.md). Thus the number of different extensions is $r=[\Gamma:J]$.

At each finite $v$ a sample $P$ of $\mu_v$ determines almost surely a single orbit
$$
 \xi_v(P)\in J\backslash\Gamma / D_w,\qquad w\mid v.
$$
This means the orbit of the place tag of any compatible lift. It is well-defined by [localorbit (7)](localorbit.md). The preimages are measurable by compactness of the restriction images and measurability of calibration. For a $J$-orbit $O$ on the places above $v$ its probability is
$$
 \Pr(\xi_v=O)=\sum_{u\in O} n_u/n_v
             =\frac{|O|}{|\Gamma:D_w|}.
$$
The second equality uses the common local degree in a Galois extension. Thus the finite random variable is determined by the **individual price**, and its distribution is determined by the **global geometry and splitting**, independently of the chosen admissible law.

At a completely split $v$ all $r$ classes occur with probability $1/r$. These are distinguishable by ground inputs as in [field laws §5](fieldlaws.md). In particular there are at least $r$ distinct prices in the support, the Shannon entropy of the finite variable is $\log r$, and any discrete admissible law there has Shannon entropy at least $\log r$. No differential entropy for a space of functions is meant.

There are infinitely many completely split primes. For a short argument take an integral primitive element for $L/K$ of minimal polynomial $f$ and exclude the finitely many primes dividing the discriminant or the index of the generated order. The nonconstant integer polynomial $\prod_{\sigma:K\to\mathbb C}\sigma f(t)$ takes nonzero values with infinitely many prime divisors. Indeed, translate the variable to give nonzero constant term $c$. If a finite list with product $B$ sufficed, evaluation at $cBt$ and division by $c$ would give integers congruent to 1 modulo every listed prime with arbitrarily large absolute value. A prime divisor outside the exclusions gives a prime of $K$ with a root of $f$ in the residue field. There is a place of residue degree one, and unramified Galois symmetry gives complete splitting.

Consequently, a family supported on a **single price** at all but finitely many finite places would force a unique geometric extension to every finite Galois field, hence to algebraic coefficients by taking normal closures. More generally, a uniform cap $b$ on support sizes away from finitely many primes bounds the number of extensions on every normal field by $b$ and also on an algebraic closure. Indeed $b+1$ distinct extensions could be distinguished on finitely many tensors in one finite normal field. The same argument applies to a uniform entropy cap for discrete laws, with $b$ the integer part of the exponential of that cap.

The converse has not been proved. A unique global geometry over the larger field leaves open how many admissible prices occur at a given prime and whether one price can meet all the inequalities at once. In particular a pointwise supremum comparison cannot simply be read as a deterministic law.
