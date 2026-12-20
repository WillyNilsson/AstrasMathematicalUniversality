# Round 56 · What the permutation polynomial can tell us about measurement resources

Research draft for independent review. This builds on the proposed distributed parity result of round 55. The algebraic bounds on nonnegative tensors stand independently of that operational interpretation. All tensors are finite. No hardware experiment, formal verification or priority claim.

## BRIDGE-056 · One polynomial loses information, a sequence recovers it

For a real order-h tensor F with equal slot dimensions let P_F(r) be the sum over slot permutations σ of r raised to the number of cycles times the inner product of F with its permuted copy. Round 55 used the first positive integer r with P_F(r)>0 to detect the least dimension of a common subspace on which the form is nonzero. Contrast this with

    Q(F) = max |F(x_1,…,x_h)|,   ‖x_i‖₂=1,

where the slots have separate directions. For nonnegative F, complex, real and nonnegative real optima agree by taking entrywise magnitudes. The latter is the proposed quantum bias for a probability tensor of binary addresses. In fact every nonzero nonnegative tensor already has common witness dimension one by testing the all-ones vector.

**Separation.** The following symmetric probability matrices were found by enumerating small integer masses.

    A = [[0,3],[3,4]]/10,    B = [[1,4],[4,1]]/10.

Both have maximum entry 0.4 and squared Frobenius norm 0.34. Their entire polynomials coincide, P(r)=0.34(r²+r), since transposition fixes both. Yet Q(A)=(2+√13)/10 and Q(B)=1/2 by their eigenvalues. The original polynomial and classical optimum together cannot determine the quantum optimum.

**Recovery by labelled copies.** Embed slot i in its own orthogonal summand of a common direct sum. Let L(F) denote the embedded tensor. For s copies set T_s=L(F)^{⊗s} with all hs slots retained. For slot dimensions d_i, define

    M_s = P_{T_s}(1) / Π_i [d_i (d_i+1) … (d_i+s−1)],
    D_s = Π_i binomial(d_i+s−1,s).

Then for the complex injective norm, in particular Q for nonnegative F,

    M_s^(1/(2s)) ≤ Q(F) ≤ (D_s M_s)^(1/(2s)).

In particular Q is the limit of either side for fixed dimensions and order. The copies are algebraic, not additional entangled systems or extra observations. This transformation uses the original entries of F. It cannot be computed from P_F alone in general.

**Derivation.** For a vector g of independent standard circular complex Gaussians, P_T(1)=E|T(g,…,g)|². On expansion each matching between conjugate and ordinary factors gives a permutation contraction, by the Gaussian moment identity E[z^a conjugate(z)^b]=1[a=b]a!. With orthogonal labels this evaluates the 2s-th absolute moment of F on independent Gaussian vectors. Divide out the radial moments in M_s to obtain the moment on independent uniform complex unit spheres. This proves the lower bound. Equivalently, regroup F^{⊗s} slotwise and orthogonally project each group of s copies onto its symmetric subspace, giving a tensor W_s. Only permutations respecting the labels contribute to P_{T_s}(1). Thus P_{T_s}(1)=(s!)^h ‖W_s‖², and D_s M_s=‖W_s‖². Pairing with the unit tensor of optimizing directions repeated s times gives Q(F)^s≤‖W_s‖ by Cauchy–Schwarz. The binomial factors grow polynomially in s at fixed dimensions. For signed tensors this argument recovers the complex norm, which need not equal the real norm.

**Finite certificate.** In the two binary slot case compute M_s by expanding the s-th power of the bilinear polynomial. Divide each squared coefficient by the two matching binomial coefficients, sum and divide by (s+1)². Independently, for a matrix F with squared singular values λ,μ, (s+1)² M_s=Σ_{j=0}^s λ^j μ^{s−j}, by evaluating the symmetric projection in singular-vector coordinates. The second method uses the recurrence with trace and determinant of FFᵀ. The two calculations agree exactly for s=1,2,4,8,16,32,40. At s=40 rational comparison gives M_40(A)>41² M_40(B), certifying strict separation without rounding the roots. Direct singular values are cheaper for matrices. The moment argument extends to higher order and does not guarantee efficient computation there.

**A sharper certificate using six copies.** Fix slot i and let Y be the squared Euclidean norm of the vector left by contracting every other slot with independent uniform complex unit vectors. Then Y≤Q² by optimizing the last direction. Conditional on the other slots, integrating the last direction gives

    E[Y^s] = binomial(d_i+s−1,s) M_s,

since the 2s-th absolute moment of a single coordinate on the complex unit sphere is the reciprocal binomial factor, by the same Gaussian radial calculation. Therefore for F nonzero and M_0=1,

    Q² ≥ (d_i+s−1)/s · M_s/M_{s−1}.

Use the largest slot dimension for the strongest such bound. For A with s=6 this gives Q(A)≥0.51897 (rounded down), while the original upper bound gives Q(B)≤0.51892 (rounded up). The script compares sixth powers of the squared bounds exactly. This is the first separation for this particular comparison in increasing s. For matrices alone even two moments suffice in this example. The first determines λ+μ and the second determines (λ+μ)²−λμ, hence both roots. More generally the first k normalized values D_s M_s determine the squared singular spectrum of a matrix of rank at most k up to zero padding, since the generating function of these complete homogeneous polynomials is the reciprocal of Π_j(1−λ_j t). Inverting the series through degree k recovers that denominator. The higher-order bound requires no matrix spectrum.

## RESOURCE-056 · A family of measurement budgets

Use h isolated encoders, one uniform independent pair of signs X_i each, an independent address a with probability tensor p, and a decoder knowing a. Each encoder sends one classical bit. The goal is the product of signs at the requested coordinates. Bias means twice success probability minus one. No encoder learns its address unless explicitly supplied.

Here is a resource model with three classes of sites. C sites use classical shared randomness, Q sites may share arbitrary finite-dimensional entanglement among themselves and the decoder, and R sites have their own address in time. R sites can also be implemented with independent hypothetical PR boxes connected only to the decoder and used as a simulation of address access for the selected sign. The PR case below assumes these dedicated boxes, no general network of non-signalling resources.

For the specified independent resources, optimal bias is

    max Σ_a p(a) Π_i v_i[a_i],    v_i ≥ 0,

where the local unit balls are ℓ₁ for C, ℓ₂ for Q and ℓ∞ for R. Equivalently sum over the R indices, fix the C indices at their most advantageous joint slice, then take the injective Euclidean norm in the Q indices. This is a mixed tensor norm for nonnegative arrays. The norm on signed arrays is obtained by allowing signs and maximizing the absolute multilinear pairing. Its operational meaning here is asserted only for nonnegative address laws.

**Justification.** Condition on classical randomness. For a classical site the two absolute correlations of a binary response with the two signs sum to at most one by sign alignment. Revealing the requested sign from each R site for free gives an upper bound because its other local variables are independent of the remaining task given a, and the decoder can simulate its response. For Q sites the round 55 reflection argument applies to the remaining nonnegative weights. In brief, averaging each signed response observable against the selected input sign gives C_0=(L+R')/2 and C_1=(L−R')/2 for two Hermitian contractions, the odd parts on the two opposite input pairs. Simultaneously dilate each contraction H by the block reflection with diagonal H,−H and off-diagonal √(I−H²), using the same input embedding. Each term contains only one local operator, so compression preserves the correlations. The squares of C_0 and C_1 sum to I. Their absolute values therefore commute and have joint eigenvalue vectors on the unit quarter-circle. Taking the decoder's signed message average gives a contraction for each address. Bounding each term by the tensor product of local absolute values and then taking the largest joint eigenvalue yields the displayed upper bound. Classical response correlations enter as scalar factors by averaging messages with their output signs. The ℓ₁ maxima occur at coordinate vectors and ℓ∞ maxima at all ones. Equality uses fixed coordinate reports, independent Bell pairs with local observable v_0 x_0 Z + v_1 x_1 X and decoder Z or X according to the address, and direct reporting at informed sites.

For a PR simulation encode signs as bits x,y. The encoder inputs x XOR y and the decoder inputs a to a box producing uniform local bits u,v with u XOR v = a AND (x XOR y). Sending x XOR u permits recovery of the requested bit by XOR with v. Both local marginals are uniform. These boxes are hypothetical beyond-quantum correlations. The decoder's share and the message can be simulated given the selected bit for this protocol. Even allowing any local use of one such box per R site cannot beat revealing its independent local data to the decoder in the upper bound. No claim is made for entangled encoders wired adaptively to general boxes.

For independent fair addresses the biases are 2^(−|C|−|Q|/2). Thus upgrading a classical site to entangled or an entangled site to informed multiplies bias by √2. This simple rate fails with correlations.

## SEARCH-056 · Automatic choice of representations and resources

For p in binary lexicographic order, the search found

    p=(0,0,0,3,3,2,2,3)/13.

With a budget of one entangled site, upgrading the first site uniquely maximizes bias at √18/13. The other two give √13/13. With two upgrades, the optimal pair is sites 2 and 3. Fix site 1 at its second coordinate, giving [[3,2],[2,3]]/13 of norm 5/13. Keeping site 1 entangled gives at best √(11+√85)/13. This is a strict counterexample to irrevocably taking the best upgrade first. The search enumerates three-bit weights 0 through 3 with total mass 1 through 16, retaining a high certified loss ratio. Integer square root enclosures guide selection and the displayed example is checked by exact eigenvalues. This search selects a measurement architecture, not a basis change with no cost.

A separate algorithm accepts a multilinear evaluation oracle. At each trial choose an ordered composition of n slots into b contiguous runs and assign one random integer vector to each run. Try fewer runs first. A nonzero value certifies a representation of a witness using those runs. A zero value is inconclusive unless a separate proof excludes the pattern. With independent coordinates from a set of size L a nonzero restricted polynomial fails one trial with probability at most n/L by the polynomial identity bound. The number of compositions may be exponential.

The same technique tests common dimension r without requiring contiguity. Choose an r-by-d matrix of directions and n random coefficient vectors in r dimensions, then evaluate on the resulting n combinations. The polynomial is nonzero exactly when m(F)≤r. The false negative probability for one trial is at most 2n/L. When a tensor train is available, each evaluation uses ordinary matrix products. This gives one-sided randomized discovery without enumerating n! permutations. Our supplied code implements both searches on the examples. Failure probabilities assume independent uniform draws, whereas seeded diagnostics are reproducible checks.

## RUN-056 · An exponential bound with a testable ordering assumption

Let a nonzero order-n multilinear form have minimum witness dimension m. Suppose an evaluation using m contiguous runs of equal arguments within each run is nonzero. Then the sum of its n+1 consecutive cut ranks is at least

    2^m + n − m.

Indeed the m witnessing vectors must be independent. At the boundary after j runs, use every j-subset of a variable common basis in their m-space for the left runs and complementary indices for the right runs, in fixed order. The basis can be chosen so all diagonal evaluations are nonzero at once. Each is a nonzero polynomial since a permutation can restore the original witness, and the product with the basis determinant is nonzero. A cross evaluation between distinct subsets omits a basis direction and vanishes by minimality. The resulting diagonal minor after evaluating the two halves has size binomial(m,j), so the cut rank is at least that large. Summing these bounds including endpoints and adding at least one per remaining cut proves the claim.

Thus for a first reversal gap hidden from all fixed randomized k−1-output channels, m≥k−1 by the row-space argument of round 52. With this additional run hypothesis a d-state model must satisfy 2d≥2^m+n−m by the triangular rank bound. No unconditional exponential result follows. An arbitrary slot permutation can change the consecutive ranks. A successful reordering is not automatically a proof for the original chronology.

**Test of the condition.** In dimension d consider a product of two determinants on 2d inputs. Interleaving their arguments permits d runs of length two by repeating a basis. Grouping the determinants consecutively requires 2d−1 runs, since each determinant needs d independent arguments and only the boundary can be shared. Both have m=d. For d=2,3,4 the search returned these exact minimum run counts. These examples test the multilinear lemma, not a physical sensor. They illustrate how the same underlying contractions can differ in the cost of a schedule. The unrestricted-delay exponential gap remains open.

### Reproduce

Run python3 diagnostics/check56.py using the standard library. The verbose script also runs the resource search. The 45 routine checks comprise one polynomial collision, fourteen moment comparisons, one strict interval separation at 40 copies, six sharper comparisons, three placement scores, six run witnesses, six common-dimension witnesses and eight PR input cases. Discovery and randomized checks are not a literature review or a proof of the quantum upper bound.
