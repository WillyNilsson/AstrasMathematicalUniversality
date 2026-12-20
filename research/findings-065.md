# Round 65 · Curvature from repair costs and optimal distortion of loop constraints

Research draft for independent review. Classical ingredients include the derivative of nearest-point projection, singular values, Helly's theorem and orthogonality of parity characters. No claim of novelty or formal verification.

## CURVE-065 · Inverting a nonlinear repair measurement

Let M be a smooth embedded submanifold in Euclidean observation space, without boundary nearby. Suppose z=y+tν lies in a smooth tubular neighborhood with unique nearest point y, unit normal ν and t>0. More precisely assume the nearest-point map π is smooth there and the normal offset is before any focal point. Define f(z)=dist(z,M)²/2. Only scalar evaluations of f are required in the ideal differentiable oracle model.

**Reconstruction.** Put g=∇f(z), J=I−Hess f(z). Then

    y=z−g,    t=‖g‖,    ν=g/t,    T_y M=range J,
    S_ν = (I_T − (J restricted to T)^(-1))/t.

Here S_ν is the shape operator in the measured normal direction with convention ⟨S_ν u,v⟩=⟨ν,II(u,v)⟩. The normal component of the second derivative of an embedding is II. Thus the recovered tangent operator includes signed principal curvatures for this oriented normal.

**Proof.** Differentiating f=‖z−π(z)‖²/2 removes the derivative of π by normality, yielding g=z−π(z) and J=Dπ(z). Differentiate ⟨z−π(z),v(π(z))⟩=0 along an ambient input h for any tangent field v. The resulting equation is

    (I_T−t S_ν)Dπ(z)h = projection_T h.

Invertibility gives the stated range and formula. Equivalently, if μ is a nonzero eigenvalue of J the corresponding curvature is (1−1/μ)/t. At t=0 the Hessian alone records the normal projector. In codimension above one the experiment gives one normal component of II. Having recovered y and the normal space, further probes at small offsets along an orthonormal normal basis recover all components by linearity in ν. This recovers local extrinsic geometry, not a global manifold.

**Limits and conditioning.** Ordinary scalar queries approximate derivatives through differences. No exact finite-query guarantee for unrestricted smooth surfaces follows. If f has bounded fourth derivatives nearby, central Hessian differences have truncation error O(h²) at step h, while bounded absolute value errors η can contribute O(η/h²). On a fixed known tangent space the inversion error is bounded by ‖J_T^(-1)‖ ‖Ĵ_T^(-1)‖ ‖Ĵ_T−J_T‖/t by the inverse difference identity. This assumes both restrictions invertible and t known. Small offsets and misidentified tangent spaces can be problematic.

**Independent scalar experiment.** Take M={(x,κx²/2)}, z=(0,t), with signed t for a fixed upward normal and 1−tκ>0. For a probe (h,t) the nearest parameter x solves h=(1−tκ)x+κ²x³/2. Its right side is strictly increasing, and the squared distance objective is coercive. Choose rational x to generate h and the exact optimal cost D(h)=(x−h)²+(κx²/2−t)². The estimator receives h, t and D(h), using evenness and D(0)=t². Set E=(D(h)−t²)/h² and estimate κ by (1−1/(1−E))/t. This uses the Hessian of the half-squared cost. In the example κ=2, t=1/8 the estimates approach 2 as x halves from 1/8 to 1/512. The 250 two-direction checks test algebraic matrix inversion only. The 36 parabola sequences test actual distance minimization and finite differences.

## STRETCH-065 · Exact cost of the V64 three-loop conflict

For a fixed list of invertible loop transports, minimize the worst length multiplier in either direction over all positive definite root metrics G. Write K(G)=max_H max(‖H‖_G,‖H^(-1)‖_G). This measures distortion per supplied loop, without counting repeated words or assigning costs to the original graph edges.

For the V64 matrices

    A=[[1,0],[0,−1]],  B=[[0,1],[1,0]],  C=[[5,6],[4,−5]]/7

each pair is exactly compatible. For all three the proposed optimum is

    K_* = (√288+1)/√287 ≈ 1.060768779,
    G_* proportional to [[16,1],[1,18]].

**Proof.** Normalize det G=1 and write G=[[t+x,y],[y,t−x]], t=√(1+x²+y²). The squared singular values of a transport in this metric multiply to one since |det H|=1. Their sum tr(G^(-1) Hᵀ G H) equals 2+4u², where direct substitution gives u=y, x, (−t−5x+5y)/7 respectively. The length multiplier is √(1+u²)+|u|. Let m be the largest absolute u. Then t≤7m+5(y−x). The Euclidean Cauchy–Schwarz inequality applied to (√287,−1,1) and (1,x,y) gives

    √287 + y−x ≤ 17t ≤ 119m+85(y−x).

In particular √287≤119m+84(y−x)≤287m. Equality holds at (t,x,y)=(17,−1,1)/√287, where all three absolute u equal 1/√287. The equality conditions also give uniqueness after normalization. The diagnostic compares the original matrix trace directly to the formulas at 3,205 rational grid points and at the optimizer. The inequality proof covers all metrics.

## PROFILE-065 · How many constraints determine the best distortion?

For a finite nonempty family define κ_j as the maximum, over subfamilies with at most j loops, of their infimum K. This nondecreasing profile measures severity as well as the first incompatible size. In dimension d let D=d(d+1)/2. Then

    κ_D = κ_full.

**Proof.** For any fixed trial k≥1, normalize tr G=1. Each loop requires G positive definite and

    k^(−2)G ≤ HᵀGH ≤ k²G

in the positive semidefinite order. This is a convex set in the trace-one affine space of dimension D−1. For a finite family Helly's theorem applies even to nonclosed convex sets. If k>κ_D every subfamily of size at most D is feasible, hence so is the whole family. Take the infimum over k. The opposite inequality follows from inclusion.

For the three reflections the profile is 1,1,1.060768779… . In dimension two the bound of three is therefore sharp even for positive distortion. The profile of infima alone misses nonattainment. For a single shear [[1,1],[0,1]] the metrics diag(ε²,1) turn it into [[1,ε],[0,1]] in orthonormal coordinates. Its infimum is one, while no positive invariant metric exists. Record feasibility at the endpoint separately. If needed, a fixed lower eigenvalue floor with trace one makes the search compact at the price of changing the admissible metrics. The profile depends on the specified generators, and is invariant under simultaneous coordinate conjugation with unrestricted metrics.

## ADAPT-065 · An adaptive advantage for balanced parity recovery

Use the V64 promise of two equal hidden blocks on n even slots, with the block labels identified up to simultaneous complement. A query on an even subset returns 4 or 0 according to whether the hidden subset parity is even or odd. An odd-sized query is useless. The predetermined optimum is n−2 by V64.

**Splitting lemma.** For any current set of M>1 possible partitions, some even query splits it with absolute count imbalance strictly below √M. Choose one representative x per class and average (Σ_x (−1)^(q·x))² over uniformly random even masks q. Each diagonal term contributes one. For x and y inequivalent, x XOR y has two differing coordinates. Toggling these two positions in q pairs masks with opposite cross terms. Hence the mean is M. The zero mask has square M²>M, so some mask has square strictly below M. In particular for integer imbalance the larger child has size at most

    b(M)=floor((M+floor(√(M−1)))/2).

As b is monotone, iterating this bound until one gives a deterministic worst-case adaptive query upper bound. One may pick the most balanced mask at each node by exhaustive search. This is a statement about queries. It supplies no efficient algorithm to maintain a list of exponentially many candidates.

For 100 slots the initial count is binomial(100,50)/2. Integer iteration gives 97 queries, with last sizes 56,31,18,11,7,4,2,1. The information lower bound is 96. This proves a strict improvement over the 98 predetermined queries under the promise. Whether 96 suffice remains unresolved here. The 100-slot calculation is a bound, not a constructed decision tree. Actual greedy trees were traversed on all candidate partitions at n=4,6,8,10,12,14, giving depths 2,4,6,8,9,11. Counting proves optimality at 12 and 14.

### Reproduce

Run python3 diagnostics/check65.py with the standard library. The 3,501 cases comprise six finite decision-tree depths, one large bound, three optimizer traces, 3,205 metric grid points, 250 tangent inversions and 36 curvature sequences. The four general arguments are draft proofs for independent checking.
