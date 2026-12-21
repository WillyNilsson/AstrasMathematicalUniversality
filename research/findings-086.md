# V86 · How many labels and how much time?

HIERARCHY-086. One A–E research round continuing V45–46 and V85. Draft for independent review. No formal verification or priority claim.

## A · A sharp hierarchy of observation alphabets

Use the centered real function space H on n uniform states, dimension n−1. For a deterministic partition let S be its centered functions. With efficient unit target r and nuisance space U perpendicular to r, V85 gives reported information J(S)=‖P_(S ∩ U-perp) r‖². Compare separate report evaluations, without pooling different reports before refitting.

**Compression.** For all partitions with at most k labels at once, U can be replaced by a subspace of dimension at most k−1. Each P_S U has dimension at most k−1. Take k−1 generic vectors from U. For any one partition failure to span P_S U is the vanishing of suitable minors, at least one of which is a nonzero polynomial if the image has positive rank. Finitely many such proper exceptional sets cannot cover the choices. Preserving all images preserves every refit. If U is already small, keep it.

**Strictness.** For every k≥2, put n=k+2, index by 0 through n−1, and center the two vectors with entries i and (n+1)^i. Call their span T and normalize the first vector to r. Model A takes U=T-perp inside H, dimension k−1. Model B takes U=r-perp inside H, dimension k. Both have full information one. They are realizable by exponential families with these scores.

No nonzero vector in T has two different unordered pairs of equal coordinates. The slopes ((n+1)^j−(n+1)^i)/(j−i) are distinct. For fixed right endpoint j they strictly increase with i by strict convexity. Every slope ending at j exceeds (n+1)^(j−1), an upper bound for earlier endpoints. Two ties would therefore force both coefficients to vanish. A partition into at most n−2 cells imposes at least two ties, so both models give zero on every such report.

At n−1 labels merge just one pair. Model B still gives zero. Take w nonzero in T orthogonal to r. Choose a pair where w differs. The single tie then allows a vector r+λw, giving positive information in A. Thus the first separating alphabet is exactly k+1. The state count is minimal under unit normalization, since a k+1-label report on only k+1 states is full observation when all labels occur.

The compression bound is itself sharp. For Model B on the reports through k labels, a putative realization with nuisance dimension u≤k−2 and unit residual would have u+1 independent centered score columns including the target. Select u+1 independent rows and report those states as singletons, pooling the rest. The projected columns stay independent on these rows. This report has at most k labels and positive information, a contradiction.

## B · The first detectable time-reversal order

Consider an n-state stationary chain with uniform initial law and transition matrix

    P(θ) = (11ᵀ − I + θK)/(n−1),    Kᵀ=−K,    K1=0,

where 1 denotes the all-ones vector. Take |θ| sufficiently small for nonnegativity. A fixed sensor assigns c≥2 nonempty position labels. Let d be the smallest Taylor order at zero of any nonzero word probability difference from its reversal. If none exists call the record reversible. The argument allows general skew perturbations of the complete no-loop walk. It does not impose V85's cyclic translation symmetry.

**Sharp bound.** Transposition replaces θ by −θ. Thus d is odd. Either d=1, the record is reversible, or

    3 ≤ d ≤ 2(n−c)−1.

The shortest distinguishing word then has d+1 letters. For two colors d=1 is impossible. Every odd d≥3 occurs with two colors and exactly (d+5)/2 states, the smallest possible in this class. For each c≥2 and n≥c+2 the upper bound is attained.

### Reduction to a shortest product

Write D_a for the diagonal mask of color a. A pure product of length l in transitions is

    1ᵀ D_a0 K D_a1 K ... K D_al 1.

The shortest odd length of a nonzero pure product equals d. Expand the transition factors in each word. An identity factor merges neighboring masks or gives zero. A factor 11ᵀ splits the scalar expression into a product of shorter pieces. A nonzero term with an odd number of K factors must therefore contain a nonzero odd pure product. Conversely a shortest such product appears as the top coefficient of its own word, divided by n(n−1)^d. Its reversal negates this coefficient. This also proves that longer words cannot reveal a lower order.

### Dimension argument

Let Q be centering, f_a=Q D_a 1 and f_(ua)=Q D_a K f_u. Depth counts letters after the first. Let V_j span these vectors through depth j. V_0 has dimension c−1. An odd product of length 2j+1 is, up to sign, f_uᵀ K f_v for two depth-j vectors, by skew symmetry and KQ=QK=K. The corresponding word is u followed by the reverse of v.

Suppose all odd products shorter than 2j+1 vanish. Through depth j, vectors of opposite depth parity are orthogonal. Indeed, expand f_uᵀ f_v with the central Q=I−11ᵀ/n. The identity merges the two adjacent masks. The other term separates two pure products. The total transition count is odd and at most 2j−1, so both terms vanish. Also a depth-j vector pairs to zero under K with any earlier vector of the same parity, since that odd length is at most 2j−1.

If the first signal is at 2j+1 with j≥1, the span must grow strictly at every step through j. Stabilization at i≤j would make V_(i−1) invariant under every Q D_a K and all later vectors lie there. The opposite-parity orthogonality through depth i then makes these operators interchange its two parity subspaces, since they do so on their generators. All later equal-parity K pairings vanish because they vanish on generators through depth i−1. This contradicts the signal.

At the last step, subtract earlier components from the depth-j vectors. Only earlier vectors of the same parity are needed by orthogonality, so the K pairings between the residuals are unchanged. A nonzero alternating form requires at least two new dimensions. Thus

    n−1 ≥ (c−1) + (j−1) + 2,    giving 2j+1 ≤ 2(n−c)−1.

For c=2 the initial one-dimensional space has zero alternating form. This refines the general word-length perspective of V45–46 under these specific transition and sensor assumptions.

### Construction attaining the bound

Begin with b=n−c+2 sites in two color groups of sizes b−2 and 2. Use orthogonal centered modes e_0,...,e_(b−2). The first is the contrast between the groups. The next b−3 form a basis centered inside the first group. The last is the difference of the two states in the second group. Set t=b−4. On mode indices draw the path 0 to t and attach the oriented triangle t to t+1 to t+2 to t. Orient the path toward t. Define K as the sum of e_i e_jᵀ−e_j e_iᵀ over these directed edges. Add c−2 singleton colors on extra sites with zero rows and columns in K. The baseline transition still connects all distinct sites.

Between successive K factors each mask acts diagonally in the mode matrix elements e_iᵀ D_a e_j. Group-centered modes are supported in just one color and orthogonal to the contrast within it. Only e_0 can meet a word endpoint. Therefore a contributing pure product requires a closed walk from 0 back to 0 on the mode graph. The shortest odd one traverses the path, the triangle and the path back, of length 2t+3. There are two orientations. The internal modes t+1 and t+2 require different colors, so prescribing them in order selects only one orientation. All other masks can use the first group. Every factor of that contribution is nonzero. This gives d=2t+3=2(n−c)−1 with a transition law linear in θ.

## C · Measuring elimination instead of mere change

For a known finite family of distinct exact response tables and allowed probes, let S range over remaining candidate sets with at least two members. Define

    α = min_S max_q (|S| − largest answer class in S under q)/(|S|−1).

If two tables cannot be distinguished then α=0. Otherwise greedy minimization of the largest class shrinks the number of excess candidates by a factor at most 1−α per step. Starting with M candidates, it suffices to make (M−1)(1−α)^t < 1. Conversely at a minimizing S follow the largest-class answers computed on that original S. Each test excludes at most α(|S|−1) of its members. Fewer than 1/α steps leave at least two consistent candidates. The definition is exponential to evaluate naively and uses exact answers.

This resolves V85's deliberately matched swap-visibility example. A public additive calibration changes no answer classes for a given test. For a single hidden spike α=1/(M−1). For the raw balanced sign-square family α≥1/32. To prove this take inequivalent sign lists up to global sign. Both the agreement and disagreement sets contain a plus and a minus of the first list by balance. Fix one such pair in each set. A uniform half selects exactly one of each pair with probability m(m−1)/((2m−1)(2m−3))>1/4 on 2m states. Conditional on the remaining choices the two orientations are independent. Each partial sign sum is nonzero with probability at least half. When both are nonzero the two squared sums differ. Hence a random test separates any two candidates with probability at least 1/16. Averaging over unordered pairs in S gives a test separating at least |S|(|S|−1)/32 pairs. Each separated pair has a member outside the largest class, proving the bound. The resulting probe guarantee is O(log M). It does not claim fast optimization over all candidate subsets.

## D · Searching for a witness

The algorithm in diagnostics/recovery86.py receives K and a coloring. It selects a basis of V_0 from the observed contrasts, tries the K pairings, then extends only the most recently retained generators by every mask. At each depth it keeps raw vectors independent modulo earlier layers, using exact elimination for the rank decisions. Earlier generators have already been extended. The proof in B shows that the first nonzero pairing is preserved on this retained layer. Reading back the two words produces a shortest witness. If no extension increases rank the observation is reversible. At most n−1 retained vectors are needed. This is a search given a model, not an inference from noisy word frequencies.

For the static comparison the audit searches all smaller partitions and all single merges at the separating size for n=4 through 8. For example, at eight states every report with at most six labels agrees, while the best seven-label difference is 314079490805/320073536706. The algorithm searches supplied families of reports and products. No autonomous discovery of a new mathematical language is claimed.

## E · What the two hierarchies share and where they differ

Both proofs count dimensions in centered observation spaces. In A, k labels leave k−1 directions and a generic subspace can imitate every individual projected nuisance image up to that size. In B, c−1 visible directions leave n−c places for new directions reached by a sequence. The last nonzero skew pairing costs two. This explains the different bounds without identifying the two mechanisms. An immediate experimental constraint is that a first reversal at order d≥3 with c known labels forces at least c+(d+1)/2 states in this transition class. Word length or polynomial order alone gives no uniform statistical power bound.

Run python3 diagnostics/check86.py. It checks all non-full partitions for static sizes 4–8, all 595 unordered secret pairs at eight states, and full word polynomials by direct propagation on small extremal and seeded skew examples. Run python3 diagnostics/recovery86.py for the larger search including order 43 at 24 sites. Larger examples use the basis algorithm only. At nine sites the different color counts use separately constructed chains. All results are proof drafts and exact numerical diagnostics, without literature or Lean certification.

Next questions for V87.

1. Can the delay bound be attained by translation-invariant ring walks with a fixed physical geometry as in V85?
2. Which larger classes of reversible baseline kernels still relate Taylor order to hidden dimension?
3. Can one choose the next sensor using candidate elimination when answers are uncertain, with reliable certificates for an observed time arrow?
