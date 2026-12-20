# Round 64 · Local metrics, small conflicts and curved repair

Research draft for independent review. Classical ingredients include parallel metrics and holonomy, convex feasibility, elementary parity queries and normal-ball estimates for sets of positive reach. No novelty or Lean verification claim.

## GLUE-064 · A common metric around loops

Take a finite connected graph with real vector spaces of dimension d and invertible linear edge transports T, traversed backwards by their inverses. A compatible metric is a positive definite symmetric form G_v at each vertex with TᵀG_v T=G_u for every edge from u to v. This tests exact isometry, without per-edge rescaling.

Fix a root and a spanning tree. Let P_v transport from the root to v along the tree. Each non-tree edge defines a based loop H=P_v^(-1) T P_u. All solutions come from a single root form G by

    G_v=P_v^(−ᵀ) G P_v^(−1),     HᵀG H=G for every such H.

The formula follows by propagation along tree edges and substitution into the others. This is the holonomy principle in finite coordinates. Only equality at the root after traversing the loop is required of the metric. The transport itself need not be the identity.

Solve the homogeneous linear equations for symmetric G. If the solution subspace has dimension l and meets the positive definite cone, its positive part has l−1 degrees of freedom after trace normalization. This follows by openness and positive scaling. If there is no positive form, dimension alone can mislead. The shear [[1,1],[0,1]] fixes a line of forms with only the bottom-right entry free. Every one is singular. Feasibility can be tested by G≥I in the positive semidefinite order after scaling, or maximizing the least eigenvalue at trace one with semidefinite constraints when that feasible set is nonempty.

**A sharp conflict in dimension two.** For three based loops use

    A = [[1,0],[0,−1]],   B = [[0,1],[1,0]],   C = [[5,6],[4,−5]]/7.

They can be realized by three triangles sharing one root, placing identity maps on the tree edges. Write G=[[a,b],[b,c]]. The three equations reduce respectively to b=0, a=c, and −3a+5b+2c=0. For C use its eigenvectors (3,1) and (−1,2), which must be orthogonal. Normalizing a=1 gives the following triples (a,b,c).

| Loops | Common positive metric |
|---|---|
| A,B | (1,0,1) |
| A,C | (1,0,3/2) |
| B,C | (1,1/5,1) |

All three force G=0. Thus all pairs of these chosen generators can pass and every two-generator subgroup can preserve its own geometry, while the full family fails. No assertion about every possible pair of words is intended.

Put D=d(d+1)/2. Any infeasible finite family has an infeasible subfamily of at most D loop constraints. Starting with all symmetric forms, add one loop that cuts the current subspace strictly whenever a positive solution still exists. Such a loop exists because otherwise the whole family would be feasible. Dimension drops each time. For d=2 the bound three is sharp by the example. This counts based loop constraints in a fixed presentation, not original graph edges.

## EMBED-064 · Different dimensions change the witness size

Consider one common real line and one d-dimensional target, with several parallel maps t↦t v_i for nonzero vectors v_i. Each must preserve the same unknown line metric and target metric. With the line unit normalized to have squared length one, solve

    v_iᵀ G v_i=1,   G positive definite.

For d=2 take

    (1,0), (0,1), (3/5,4/5), (4/5,−33/50).

The first three force G=I. The fourth then has squared length 2689/2500 instead of one. Each triple separately admits a positive solution. In the order 123,124,134,234 the diagnostics give the following witnesses after normalizing the first diagonal entry to one and letting the common length vary.

    (1,0,1), (1,63/880,1), (1,18/407,380/407), (1,81/2744,370/343).

Here (a,b,c) means [[a,b],[b,c]]. Divide each by its positive common squared length to restore the unit line convention.

**General sharp bound.** For d≥2 the maximum size of a minimal infeasible family in this parallel-map model is D+1. For the upper bound restore the unknown common squared length s>0. All equations are homogeneous in D+1 unknowns (G,s), so the dimension-drop proof applies.

For sharpness take D unit directions consisting of coordinate vectors and normalized pairwise sums. Their outer products form a basis of symmetric matrices by inspecting the off-diagonal entries. Choose one more unit direction whose outer product avoids each span of D−1 of the first D outer products. Each exclusion is the zero set of a nonzero homogeneous quadratic. The product is a nonzero polynomial, so a direction outside the finite union exists and can be normalized. Every D of these constraints uniquely give I. Now rescale only the last vector by a sufficiently small positive factor different from one. The original D still force I, which fails the last constraint. Every D-subfamily still has an invertible linear system and by continuity its solution is positive definite. There are finitely many subfamilies so a single perturbation works for all. This proves sharpness within the specified model. It is not a classification of arbitrary dimension-changing networks.

## CURVE-064 · Nonlinear observations and a signed correction

Let M be a set of possible observations in Euclidean space, such as the image of a nonlinear observation map. Let y be a nearest point of M to measured data z and put e=z−y, ε=‖e‖. Additional global requirements restrict the admissible observations to a nonempty subset S of M. Put δ=dist(y,S) and R=dist(z,S)². For every candidate s in S,

    ‖z−s‖² = ε² + ‖s−y‖² − 2⟨e,s−y⟩.

The extra term can have either sign. For ε>0 suppose the two open balls of radius ρ centered at y±ρ e/ε avoid M and ε<ρ. This is an explicit two-sided normal-ball condition, satisfied for example along a normal of a smooth boundaryless submanifold below its reach. Expanding the two ball inequalities gives 2|⟨e,s−y⟩|≤(ε/ρ)‖s−y‖². Taking infima with positive coefficients yields

    ε² + (1−ε/ρ)δ² ≤ R ≤ ε² + (1+ε/ρ)δ².

At ε=0 the identity is exact without the ball condition. For an affine observation space the correction vanishes by orthogonality. For the sphere of radius ρ take z=(1±ε/ρ)y. Both endpoints are attained for every nonempty S. On the unit circle choose y=(1,0), S={(0,1)} and ε=1/4. The flat estimate is 33/16. The inward and outward costs are 25/16 and 41/16, respectively. All inputs except the direction of the normal displacement have the same scalar distances. This is a sharp bound on correction in observation space. It gives no general inverse bound in parameter space.

## LEARN-064 · Recovering a compressed parity tensor from entries

Use exactly the two-block promise of the large V63 example. There are n=2b binary slots, b≥2. The unknown partition has two equal blocks. An entry indexed by the subset S of ones equals 4 when both blocks meet S evenly and zero otherwise. This comes from multiplying the two sums of all-plus and alternating product terms. No factors or block labels are supplied to the learner. The promise is supplied.

Fix slot zero as the label-zero representative. Query pairs {0,i} for i=1,…,n−2. Value 4 means same block and zero means different. Infer the last label by balance. This gives all four product terms, up to swapping blocks. The queries are fixed in advance. For n=100 the test used 98 identification queries, then 128 additional validation queries. V63's order algorithm on the learned representation used 2,601 states and found cost 199.

**Optimality for fixed queries.** Encode the unknown partition by a binary vector x of weight b modulo complement. Odd-sized queries always vanish. Every even-sized query is equivalent to one binary linear measurement of x. Fewer than n−2 fixed queries leave a nonzero, nonconstant even vector v in their kernel: restricting to the (n−1)-dimensional even subspace leaves dimension at least two, including the all-ones vector. If v has weight 2t, choose x with t ones inside its support and b−t outside. Then x and x XOR v both have weight b and are inequivalent, yet give identical responses. Thus n−2 queries are necessary and sufficient for deterministic exact nonadaptive identification. For adaptive queries the counting bound is ceil(log₂(binomial(n,b)/2)), which gives 96 at n=100. No matching adaptive lower bound is claimed.

**Why the promise matters.** Even among nonzero rank-one binary-slot tensors, a product of coordinate unit vectors can place its only nonzero entry anywhere. A deterministic exact entry learner needs at least 2^n−1 queries in the worst case to distinguish these examples. Compact representation by itself does not imply efficient identification.

### Reproduce

Run python3 diagnostics/check64.py alongside the earlier check modules. The 3,646 cases include nine metric tests, 2,352 balanced partitions through n=14, one large recovery, 128 held-out entries and 1,156 rational circle identities. Exact diagnostics are separate from mathematical proofs. No external publication or formal verification is asserted.
