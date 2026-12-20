# Round 47 · From a first reversal difference to the smallest hidden model

Draft for independent review. No formal verification or priority claim. Compare with Hankel realization theory, tensor trains, positive realization and stochastic hidden-state models in a future literature review.

## FOLD-047 · Exact inverse result up to scale

Use k≥2 letters and n≥2. Write rev for word reversal. A stationary edge-emitting model has d states, nonnegative matrices M_a, stochastic T=Σ M_a and stationary row π. A word has probability π M_w 1. Its reversal difference is p(w)−p(rev w). Only this difference through length n is prescribed. Symmetric probabilities and later differences are free.

Let G be a nonzero real length-n tensor with G(rev w)=−G(w), whose sum over its first letter vanishes for every fixed suffix. Its last-letter sums then vanish too. These conditions are necessary for the first nonzero difference of a stationary process by marginalization. Let r_j be the rank of the matrix with entries G(uv), |u|=j, |v|=n−j.

**Claim.** For every sufficiently small positive λ the minimum number of states realizing zero shorter differences and length-n difference λG is

    d* = (Σ_{j=0}^n r_j)/2.

One can use strictly positive symbol matrices and a uniform stationary law. No uniform lower bound on the allowed amplitude is claimed.

**Lower bound.** The signed series has a representation of dimension 2d by taking the direct sum of the forward representation and its transpose with exchanged endpoints and negative sign. Concatenate prefix lengths 0 to n and suffix lengths n down to 0 in a matrix of signed values on concatenations. Its rank is at most 2d. The blocks above the diagonal vanish. A maximum nonsingular minor in each diagonal block gives a joint nonsingular minor of size Σ r_j.

**Common construction.** Write U_j for the column space of cut j as functions on prefixes. Then U_0 is scalar, U_1 lies in the zero-sum letter space and U_j ⊆ U_{j−1} ⊗ R^k by fixing the last prefix letter. Choose bases X_j with X_0=1 and write their evaluations X_j(ua)=X_{j−1}(u) A_j(a). The first matrices sum to zero. Reversal gives mirrored ranks. In layer coordinates use an initial and terminal unit vector e at layer zero. Add the baseline eeᵀ/k to every symbol matrix. All following blocks carry one common multiplier t>0. For a bidirectional link between layers j−1 and j use A_j(a) in the outward block and its transpose on return.

**Odd n=2m+1.** Take layers 0 through m of widths r_0 through r_m and all links bidirectional. Write

    G(u a rev(v)) = X_m(u) H_a X_m(v)ᵀ.

This is possible since the column and row spaces lie in U_m after reversing the suffix. Full column rank gives H_aᵀ=−H_a. Add H_a/2 on the last diagonal block. Terms avoiding it are symmetric under word reversal by transposition. The shortest route touching it goes straight out, uses it once and returns. Its difference is t^n G.

**Even n=2m.** Use layers through m−1 as above. Write the alternating matrix K indexed by half-words with K(u,v)=G(u rev(v)). Its column space lies in U_{m−1} ⊗ R^k. By the real alternating normal form write K=P Qᵀ−Q Pᵀ with r_m/2 columns each, all in the column space of K. Write P(ua)=X_{m−1}(u) P_a and likewise Q. Attach a last layer of width r_m/2 with outward block P_a and return block Q_aᵀ. The shortest route touching this layer gives t^n P Qᵀ before reversal. Shorter paths again use only symmetric blocks. For m=1 the columns of P,Q are centered by the endpoint condition, so both new blocks sum to zero over letters.

**Positivity.** In both cases the sum over symbols has first row and column eᵀ and e because the first incident blocks sum to zero. Conjugate all matrices by an orthogonal matrix sending e to the normalized ones vector. The baseline becomes the constant matrix with entries 1/(kd*). Finitely many perturbation entries stay strictly dominated for small t. The sum is doubly stochastic, and contraction with the normalized ones vector gives stationary word probabilities. Taking t=λ^(1/n) proves the claim. The check script uses a rational change of basis sending the endpoints to the ones column and uniform row, which has the same baseline.

## PROFILE-047 · Which lists occur?

For this same model with freely chosen amplitude the following conditions are necessary and sufficient for an integer profile. They answer the existence question for a first reversal difference, without prescribing the symmetric part of the law.

* All ranks are positive, r_0=r_n=1, and r_j=r_{n−j}.
* r_1≤k−1. For each adjacent pair each rank is at most k times the other.
* At even length the middle rank is even. At odd length the two equal middle ranks are at least two.

Necessity follows from the spaces above, grouping one additional letter in either direction and the alternating middle matrix or slices. At odd length a one-dimensional middle space would make every alternating slice zero.

For sufficiency build nested left spaces up to the middle. At the first step take r_1 independent centered vectors. At each subsequent step choose an r_j-dimensional subspace of U_{j−1} ⊗ R^k whose letter slices span all U_{j−1}. To see existence, use a variable array of size r_{j−1} × k × r_j. Full column rank in the last index and full row rank in the first each hold for some array by the adjacent inequalities. Each has a nonzero maximal minor polynomial. Their product is a nonzero polynomial over the reals so one array satisfies both. Full slice span ensures that contracting back recovers every earlier space.

At even length put any nonsingular alternating form on the middle coordinates and sandwich by the middle basis and its transpose, reversing the suffix. At odd length take k alternating slices with combined column span the whole middle space. One nonsingular slice works in even dimension. In odd dimension at least three, two maximal rank alternating forms with distinct kernel lines suffice. Unused slices may vanish. These tensors have the required ranks by successive slicing and satisfy centering. Apply FOLD-047. For a state budget d require also Σ r_j≤2d.

## SIZE-047 · A sharp amplitude obstruction for three letters

For length two on three letters, stationarity makes the entire reversal difference a single circulation

    g = p(01)−p(10) = p(12)−p(21) = p(20)−p(02).

Thus |g|≤1/3. Every nonzero such pattern has ranks (1,2,1). Allowing zeros in the model, the exact minimum is two states for 0<|g|≤3−2√2 and three for 3−2√2<|g|≤1/3. At zero one state suffices.

**Two-state upper limit.** Write stationary edge masses 00,01,10,11 as a,b,b,c with a+2b+c=1. If b=0 the process is a mixture of iid outputs. Otherwise given the hidden path each edge draws from its own distribution. The signed pair difference is affine separately in each of the four distributions, since contributions using the same edge twice cancel. Extremes therefore occur at deterministic labels.

Denote the four edges by A,B,C,D in that order. The antisymmetric adjacent-edge masses consist of the directed triangles A→B→C→A and D→C→B→D of respective weights

    u=ab/(a+b),    v=bc/(b+c).

For example the net B→C mass is b²/(b+c)−b²/(a+b)=u−v. A triangle contributes zero if two labels coincide. If both survive their signs oppose since they share B,C in opposite order. The largest |g| is max(u,v), attained by keeping one triangle and collapsing the other. For fixed b maximize by setting a=1−2b,c=0 or conversely. Maximizing b(1−2b)/(1−b) on [0,1/2] gives b=1−1/√2 and value 3−2√2. Continuity supplies all smaller magnitudes and swapping labels reverses sign.

**Three states.** Use the current state as the emitted symbol on a stationary random walk on the three-cycle. Clockwise step probability q and counterclockwise probability 1−q give g=(2q−1)/3. A one-state source is iid. This closes the classification. The threshold concerns a single directed pair difference, not total variation, which here is 3|g|.

## JOINT-047 · Multiple explanations and stability

Take several equal-length signed contrasts as a vector G(w), all zero at shorter lengths. For a common real linear representation with one initial row, shared transitions and an output matrix, flatten with prefixes as rows and (suffix, contrast) as columns. Let the ranks be R_j. The exact minimum common dimension, with later coefficients free, is Σ R_j. The triangular minor argument still works. For the upper bound use the residual functions G(u·) on suffixes of length n−|u|, one space per length. Appending a letter restricts the residual to suffixes beginning with that letter, so it defines a linear map to the next space. Start at the empty prefix and evaluate only the final layer at the empty suffix. Later coefficients vanish. This is the finite homogeneous Hankel construction.

For example, the indicators of 00 and 01 each cost three dimensions individually but together cost four, with ranks (1,1,2). These are abstract signed outputs. The shared minimum need not describe separate normalized probability models. For several reversal differences, the even central cut gives a family of alternating forms. Its common kernel is the intersection of the individual kernels. For example in dimension three the forms on coordinate planes 12 and 23 have zero common kernel although every linear combination is singular. Hence a single scalar symplectic form may miss distinctions. This observation does not prove a joint positive realization theorem.

**Scale-sensitive refinement.** For any such joint representation of dimension D let S_l be the Euclidean norm of all coefficients at length l, with S_n>0. Let E_D be the Frobenius tail after retaining the largest D singular values pooled over the length-n cuts. For any positive weights w_0,...,w_n,

    E_D² ≤ Σ_{i≠j} (w_i/w_j)² S_{n+i−j}².

Scale the concatenated matrix's block rows by w_i and columns by 1/w_j. Its rank remains at most D, and the block diagonal retains the pooled singular values. The off-diagonal squared norm gives the bound by best rank-D approximation. One may minimize the right side as a convex function of log weights. Only lengths through 2n are needed.

For a concrete relative statement suppose all shorter norms are at most ε S_n and all longer ones through 2n at most C S_n, with 0<ε≤C. Taking w_i=(ε/C)^(i/(n+1)) gives

    E_D / (√(n+1) S_n) ≤ √n (ε C^n)^(1/(n+1)).

Thus bounded relative growth after onset plus vanishing relative earlier discrepancies forces a vanishing pooled relative tail for fixed n. This is a sufficient condition and can be loose. It does not construct a nearby stochastic process. For an exact zero onset history take the limit. In the ternary case an uncertainty interval for |g| entirely above 3−2√2 and inside the feasible range already excludes two states. A statistical confidence interval would require a sampling model.

### Checks

Run python3 diagnostics/check47.py using the standard library. Eight rational positive realizations check every shorter word and the target tensor up to scaling, including an odd three-dimensional middle space. One shared-output example checks the ranks. Another 39 rational edge-mass choices test all 81 deterministic ternary label rules per choice against the fixed-flow optimum. These are targeted checks rather than a full benchmark, formal proof or literature review.
