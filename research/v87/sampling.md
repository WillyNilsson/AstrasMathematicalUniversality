# V87 · What does a finite experiment lose?

SAMPLE-087, MENU-087 and VALUE-087. The finite comparison and the duality below are proved in the [separate Lean project](lean/README.md). Their application to arbitrary tensors on a line uses a [hand proof](line.md). [Sharp constants and integer obstructions](rounding.md) are also hand proofs.

**A question to keep in mind.** Imagine that a machine has four equally likely settings. It can produce a 50–50 result or a 75–25 result for a yes-or-no question, but 60–40 requires changing its design or randomly switching between designs. If a sequence of questions all use the same machine, how much of that switch must be detectable? The required information has a second interpretation. It is the exact error one must allow when optimizing against arbitrary rewards on the outcomes.

## 1 · Precisely the same measurement in three constructions

Take a finite nonempty uniform source $\Omega$ of size $N$, a report $F$ and nonempty fibres $B_x=\{y:F(y)=F(x)\}$. Let $p$ be any instance of the OpenAI Dedekind zeta code's [`Price`][price]. At the origin and a finite set $s$ of sites copy the complete index of a nonempty finite set $B$. Write $C(B)$ for `p.center (View.copies s id)` on that set. Write $w$ for the width of $\{0\}\cup s$. Define the saving

$$
S(F)=C(\Omega)-\frac1N\sum_{x\in\Omega}C(B_x).
$$

The [upstream copy theorem][copies] gives $C(B)=w\log |B|$. Thus

$$
\boxed{S(F)=wH(F)=w\,\beta_Q(\mathcal I(F),\mathcal I(F))}
\tag{1}
$$

at **any** fixed finite prime $Q$ in the AAC filtration cone of any number field. Use the same uniform presentation of $\Omega$ in the sample space throughout. Here $\mathcal I$ denotes the AAC information point and $\beta_Q$ the local pairing in the arithmetic product inequality. Its diagonal agrees with squared length. The corresponding OpenAI `Arena` value, on any admissible source, is $-w\,\mathrm{entropy}(R.\mathrm{read}(F,1),F)$. That sign comes from the convention for Busemann functions.

If $F$ determines $G$, the increase $S(F)-S(G)$ is exactly $w$ times the squared distance between the local Rees readings at time one. Uniformity is required for the input slots only. For example, among four equally likely slots with a 3–1 split, the saving per unit width is $\log4-\tfrac34\log3$. A single direct copy of the binary **output** has price per unit width $\log2$. Those two tests differ.

These are [`Fibres.saved_eq`, `at_prime`, `nested` and `in_arena`](lean/V87/Fibres.lean). The tensor code and the AAC local pairing occur in the same theorem statements. The averaging and subtraction are essential for unequal fibres.

## 2 · Allow arbitrary nonzero coefficients

Let $a_i$ be $r\ge1$ nonzero elements of a field with absolute value $v$, and $b>0$ the width of a nonempty set on which all the labels are copied. For an OpenAI `Price` at $v$ let $P$ denote its actual `cost` on `View.copies s id` with coefficients $a$. Set $c_i=\log v(a_i)$. A place with an extra scale uses its scaled log value in the score when its price is so normalized. For this Lean statement $v$ itself is an absolute value in the interface.

$$
P=b\log\sum_i e^{c_i/b}
 =\max_\mu\left\{bH(\mu)+\sum_i\mu_i c_i\right\}.
\tag{2}
$$

The first equality uses the direct sum axiom and the second is the classical Gibbs variational formula, with maximizer proportional to $e^{c_i/b}$. This includes the coefficient contribution as well as the dimension contribution. See [`Diagonal.weighted`, `formula` and `maximum`](lean/V87/Diagonal.lean).

A sample $z:\Omega\to[r]$ has arithmetic score

$$
A_Q(z)=b\,\beta_Q(\mathcal I(z),\mathcal I(z))+
             \frac1N\sum_{x\in\Omega} c_{z(x)}.
$$

Every sample scores at most $P$. **There exists one sample**, independent of the number field, its filtration cone, the reading prime $Q$ and the uniform presentation, satisfying

$$
0\le P-A_Q(z)\le b\log(1+(r-1)/N).
\tag{3}
$$

See [`Diagonal.transfer`](lean/V87/ReadPrice.lean). Formula (3) does not require the existence of an Arena. Existence of the AAC cone is available by [`Rees.supply`](lean/V87/Readout.lean). The sample may depend on $a$ and $v$. Changing the *valuation of the coefficients* can change the best sample. Changing the *prime used to read the information* cannot. For fixed $r,b$, maximizing over samples recovers $P$ in the limit with a uniform error independent of the coefficient sizes.

## 3 · One sample for all reports

Use any finite outcome set $I$, any finite collection $F_j:I\to B_j$, weights $d_j\ge0$, and any real reward $c_i$, positive or negative. Define

$$
E(\mu)=\sum_j d_j H_\mu(F_j),\qquad
V(c)=\max_\mu\{E(\mu)+\mathbb E_\mu c\},\qquad
V_N(c)=\max_{z:\Omega\to I}\{E(\mu_z)+\mathbb E_{\mu_z}c\}
$$

where $\mu_z$ is the distribution of $z$ on the $N$ uniform slots. With $r_j$ possible values of report $j$,

$$
0\le V(c)-V_N(c)\le\sum_j d_j\log(1+(r_j-1)/N).
\tag{4}
$$

The proof works at each law $\mu$ with $r_j$ replaced by its occupied counts. Draw $N$ independent samples from $\mu$. For an individual report let $p$ be its distribution, $Y_i$ its value at slot $i$ and $\widehat p$ its empirical distribution. At any fixed slot,

$$
\mathbb E\frac{\widehat p(Y_i)}{p(Y_i)}=\frac{r_j+N-1}{N}.
$$

Indeed the self-match contributes $r_j/N$ and each other slot contributes $1/N$ by independence. Jensen for log and averaging over $i$ give

$$
H(p)-\mathbb E H(\widehat p)\le\log(1+(r_j-1)/N).
$$

The expected reward is exact. Add the weighted inequalities and choose a sample attaining at least the average. No independence of the reports is used. See [`Sampling.estimate` and `round`](lean/V87/Sample.lean) and [`Sampling.experiment`](lean/V87/Experiment.lean), which reads the same sample in each Arena and each arithmetic Rees space on admissible sources. Equation (1) also reads each term with tensor prices.

The log bound is the classical plug-in entropy bias estimate. See L. Paninski, *Estimation of entropy and mutual information*, Neural Computation **15** (2003), 1191–1253, [doi:10.1162/089976603321780272](https://doi.org/10.1162/089976603321780272), Proposition 1 as quoted in Jiao, Venkat, Han and Weissman, [*Maximum Likelihood Estimation of Functionals of Discrete Distributions*](https://arxiv.org/abs/1406.6959), equation (88). We use the elementary proof above, with no statistical asymptotics. A different question is whether any deliberate choice of the sample improves the bound. That leads to the following identity.

## 4 · Exact duality with information about a hidden choice

Instead of requiring a uniform sample immediately, take any finite list of available laws $\nu_z$ on $I$ and a desired law $\mu$ in their convex hull. Reproduce $\mu$ by first choosing $Z\sim\rho$, then $Y\sim\nu_Z$, with $\sum_z\rho_z\nu_z=\mu$. For this mixture set

$$
L(\rho)=\sum_j d_j I(Z;F_j(Y)).
$$

The mutual informations here are **separate**. A joint report can reveal more than all individual readings suggest. The exact identity is

$$
\boxed{\displaystyle
\sup_{c:I\to\mathbb R}
  \left[E(\mu)+\mathbb E_\mu c
   -\max_z\{E(\nu_z)+\mathbb E_{\nu_z}c\}\right]
=\min_{\rho:\,\sum_z\rho_z\nu_z=\mu} L(\rho).}
\tag{5}
$$

In fact the [Lean theorem](lean/V87/Leakage.lean) is the threshold statement for **each** $\delta$. For every reward some option comes within $\delta$ from below if and only if a single mixture preserves the target law exactly and leaks at most $\delta$. Equality is included. This implication in reverse is what makes (5) useful. A small error uniformly in rewards has a concrete explanation by mixtures.

**Proof.** By conditioning, $L(\rho)=E(\mu)-\sum_z\rho_z E(\nu_z)$. If a mixture works, average the option scores. The reward cancels, leaving at least the required target. Conversely consider the compact convex hull of $(\nu_z,E(\nu_z))$. Suppose no such mixture exists. Then the point $(\mu,E(\mu)-\delta)$ lies strictly above the hull at its first coordinate. A strict separating linear functional has positive vertical coefficient, since a point in the hull has exactly that first coordinate and lower height. Divide by the coefficient. Its remaining coordinates are a reward for which every option fails. This proves both implications. The separation argument is [`Menu.dual` and `Menu.conserve`](lean/V87/Dual.lean). It is finite-dimensional convex duality.

The more general version `Menu.dual` allows a specified vector of features in place of each law and an arbitrary score in place of its entropy. Requiring all linear rewards on the features forces conservation of exactly their means. If only some features are retained, the information interpretation still applies when their means determine all report marginals.

**Why the two developments can both measure the right hand side.** For a uniform presentation of the joint experiment put $F=F_j(Y)$. Then

$$
\begin{aligned}
w I(Z;F) &= S(F)+S(Z)-S(F,Z),\\
I(Z;F) &=\beta_Q(\mathcal I(F),\mathcal I(F))
 -d_Q\big(R_Q(F,Z),R_Q(Z)\big)^2.
\end{aligned}
\tag{6}
$$

Here $R_Q$ denotes the Rees point of a report at time one, and $d_Q$ the actual local Rees distance. The joint report refines $Z$, so the distance term is $H(F\mid Z)$. No claim that a general inner product equals mutual information is needed. See [`Menu.price_leakage` and `Menu.read_leakage`](lean/V87/ReadLeak.lean). These theorems assume the indicated uniform presentation. When the menu and target are rational, a minimizing mixture may be chosen at a vertex of a bounded polytope with rational constraints, hence rational even if the weights are real. Repeating atoms gives the presentation. The vertex argument is a hand deduction. The threshold theorem itself includes irrational laws.

For the sample menu $\nu_z=\mu_z$, every target is feasible by mixing constant samples. Taking suprema over $\mu,c$ in either order gives

$$
\sup_c[V(c)-V_N(c)]=
\sup_\mu\ \min_{\rho:\,\sum \rho_z\mu_z=\mu}\ \sum_j d_j I(Z;F_j(Y)).
\tag{7}
$$

Specifically the random variable $Z$ is now a **whole table** of $N$ outputs. One uniformly chosen entry is $Y$. Equality to zero for a fixed target and strictly positive weights means that each table used has exactly the desired marginals at **every** report. This follows by the equality case of nonnegativity of mutual information. The tables must still mix to the correct law on full outcomes. Integral marginal counts by themselves may fail this test.

## 5 · Consequence for the tensor problem

For [centered records on a line](labels.md), the reports are the far-side tuples and $c_i=\lambda\log |a_i|_v$. The best sample price converges uniformly by (4). In (7) the rewards vary freely. One can approximate arbitrary reward differences using scaled log values of integer powers of a single prime, allowing the scale to vary. Subtract the largest reward, approximate by negative integer multiples of a common mesh and take that mesh as $\lambda\log p$. Both optimized scores are 1-Lipschitz in the sup norm on rewards. For a fixed scale and a fixed set of coefficients, (7) gives an upper bound and need not be tight.

For a general [matrix product on a line](line.md) **fix the bases first**. A path chooses one coordinate on each bond and one physical label at each site using only nonzero entries. Its reward $c$ is $-\theta$ times the sum of the entry valuations along that path. The report $F_j$ is its bond coordinate. The minimum over split weights in these bases equals

$$
\max_{\mu\text{ on paths}}\left\{\sum_j\ell_j H_\mu(F_j)+\mathbb E_\mu c\right\}.
\tag{8}
$$

Indeed the log-sum inequality and the sum of the slacks along each path give one inequality. For the other, at a minimizer the gradient of the differentiable convex objective lies in the cone generated by the gradients of the tight slacks. Otherwise a separating direction remains feasible for a small step and decreases the objective. Divide the nonnegative multipliers by $\theta$. Differentiation in each $f_{ji}$ and $g_{ji}$ shows that the total masses of the transitions entering and leaving that coordinate both equal $q_{ji}=e^{-\theta(g_{ji}-f_{ji})/\ell_j}/Z_j$. These positive marginals define a probability law on complete paths by taking transitions conditionally on the current coordinate. Both inequalities are then equalities. A minimizer in the fixed bases exists by the shift and path bounds of [the geometric argument](global.md), with finitely many fixed entry valuations added. For the geometric formula take trivial valuation and $\theta=1$.

The outer minimization over bases is still required. Let $P_N$ denote its infimum when the inner law is restricted to $N$ uniform slots. With $r_j$ the cut ranks, (4) gives

$$
0\le P-P_N\le\sum_j\ell_j\log(1+(r_j-1)/N).
\tag{9}
$$

The inequality survives the infimum because its right hand side is **independent of bases**. No common bound on valuations was needed. For fixed $N$ in the discrete valuation setting this infimum is a minimum. The entropy terms have only finitely many possible values, and the rewards belong to $(\theta/N)\mathbb Z$. The possible objective values thus form a subset of a finite union of discrete translates, bounded below by (9). The trivial valuation case has only finitely many values. This supplies no bound on a search for the best basis.

For each fixed basis the reward is a sum over transitions. In using (5) with this restriction we preserve mean **transition counts**, which determine the bond marginals. We need not preserve the probability of every complete path. That distinction makes [a sharper bound](rounding.md) possible. The adaptation to matrix products, the outer infimum and the sharpness arguments are manuscript results.

[price]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Defs.lean
[copies]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Label/CenteredPrice.lean
