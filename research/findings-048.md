# Round 48 · When partial descriptions fit separately but fail together

Draft for independent review. No Lean verification or claim of priority. All models below are stationary and edge-emitting. A transition i→j emits a letter from a distribution depending on that edge, independently given the hidden path. Equivalently nonnegative symbol matrices M_a sum to a stochastic matrix T with stationary row π and p(w)=π M_w 1. Minima allow zero entries unless specified.

## COST-048 · Two-state limits for arbitrary alphabets

Write G_ij=p(ij)−p(ji). This alternating matrix has zero row sums by stationarity. To test it take any skew matrix H and score S=Σ H_ij p(ij)=½Σ H_ij G_ij. Write Δ(i,j,k)=H_ij+H_jk+H_ki.

In a two-state chain, stationary masses of edges A=00,B=01,C=10,D=11 are a,b,b,c with a+2b+c=1. For b=0 the process has no gap. Otherwise take u=ab/(a+b), v=bc/(b+c). The antisymmetric adjacent-edge flows consist of triangles ABC and DCB with weights u and v. Indeed AB and CA have net flow u, DC and BD have v, and BC has b²/(b+c)−b²/(a+b)=u−v.

For fixed hidden flow the exact maximum score is the largest of

    u Δ(i,j,k) + v Δ(l,k,j)

over four letter choices i,j,k,l for A,B,C,D. This also covers random emissions because equal-edge terms vanish by skew symmetry and each surviving product is affine in each edge distribution separately. Equivalently the score averages deterministic assignments drawn independently per edge. A violation certifies that two states cannot suffice. Passing all linear tests need only certify membership in the convex hull.

**Four-cycle.** Number the letters 0,1,2,3. Set H to +1 on 01,12,23,30, −1 on their reverses and zero elsewhere. Any triangle scores at most two in absolute value. Also

    u+v = 2b − b²[1/(a+b)+1/(b+c)] ≤ 2b−4b² ≤ 1/4,

since the denominators sum to one. Hence |S|≤1/2. For G=gH this gives |g|≤1/8. Equality occurs with four equally weighted hidden edges labelled A=0,B=1,D=2,C=3. Replacing the emitted symbol by an independent uniform draw with probability 1−t scales G by t² (the cross terms cancel by stationarity). Reversing the cycle changes sign. Thus every nonzero point on this line through magnitude 1/8 has minimum two, and every larger feasible point requires at least three. Nonzero G excludes one state.

## GLUE-048 · A complete collection of individually insufficient tests

For any map f from four letters to three, collect the **pair differences** after relabelling. This is the matrix P G Pᵀ with P_ai=1[f(i)=a]. A ternary alternating zero-sum matrix has a single parameter h, the entries along 01,12,20. For the four-cycle, h is 0 or ±g. Non-surjective maps have zero difference. A surjection merges one pair. Merging opposite vertices cancels the cycle, merging adjacent vertices leaves a triangle. Thus 57 of the 81 maps give zero and 24 retain |g|.

For g=2/15, every ternary difference is individually feasible with at most two states. A witness for +g has transition probabilities 00,01,10,11 equal to 2/3,1/3,1,0 and stationary weights 3/4,1/4. Edge 00 emits 0 with probability 4/5 and 1 otherwise, 01 emits 1, and 10 emits 2. Triangle weight before mixing is 1/6 and after mixing is 2/15. Swap two labels for the negative case. Uniform noise covers all smaller magnitudes.

Yet the complete collection requires exactly three states. For an upper bound take hidden states A,B,C with stationary row (3,1,1)/5. From A stay with probability 2/3 emitting 0, or move to B emitting 1. From B always go to C emitting 1 with probability 1/3 and 2 otherwise. From C go to A emitting 3. Multiplication gives G=(2/15)H. Uniform noise and reflection extend this to 1/8<|g|≤2/15, where the lower bound above applies. No claim for larger magnitudes.

**Why the local data determine the global obstruction.** For k letters, map i,j to two singleton labels and all others to the third. The first pair entry reads G_ij directly. Taking all i<j among the first k−1 letters determines the last row and column by zero sums. These (k−1)(k−2)/2 ternary readings are minimal for universal linear recovery because this is the dimension of the space, and each reading supplies one scalar. All small directions are achievable by the stationary pair matrix 11ᵀ/k²+G/2 with uniform marginal and current-state emissions. For four letters only three chosen views suffice.

This is a failure of a shared two-state explanation for compatible data. The local fits can use different hidden mechanisms. We do not assert that every full ternary pair law or longer recording admits a two-state explanation. The four-cycle has rank two for any nonzero g (opposite rows negate one another). Thus its rank profile (1,2,1) and the minimum up to scale from round 47 do not detect the extra state.

## IDENT-048 · What full observation fixes

First differences alone leave even the whole visible law undetermined. For a fixed 0<g<1/8 use the balanced two-state four-cycle witness and independently refresh each symbol with probability 1−√(8g) from any fixed distribution. The same cancellation yields gH in every case while the marginal varies. All these models are minimal for that gap.

For the full word law recall the classical minimal linear realization argument. Assume the prefix rows π M_u span all rows and suffix columns M_v 1 span all columns, and the same for a second realization. Equal laws imply that any relation among prefix rows in one model holds in the other, by testing all suffixes. The prefix correspondence is therefore an isomorphism S on the right, with π'=π S, M'_a=S⁻¹ M_a S and S1=1. This proves uniqueness up to similarity for linearly minimal realizations. It does not imply a permutation of hidden states. Minimal positive state count alone does not guarantee both span assumptions.

**Concrete ambiguity even for full laws.** In two states let M_a=11ᵀ/12+E_ij/6 for a=2i+j, with E_ij the single-entry matrix. Their sum has every entry 1/2 and π=(1/2,1/2). Take S with diagonal 9/10 and off-diagonal 1/10. Conjugation keeps all symbol entries positive (the largest negative correction in magnitude is (1/8)(9/10)/6), preserves π and 1, and leaves every word probability unchanged by telescoping. The 00 entry of the transformed M_0 is 1/12+(9/8)(9/10)/6, absent from the original entries, excluding any permutation. Both are minimal because G_01 is nonzero. Varying S near this choice yields a continuum. Thus a common observable structure can coexist with different internal transition and emission parameters.

## SWAP-048 · Exact small-amplitude pair result for permutations

Prescribe one or several simultaneous letter permutations P on both positions, with unchanged single-letter laws and prescribed pair contrasts λG_P, each with vanishing row and column sums. For all sufficiently small λ>0 the minimum state count is

    1 + min rank X
    subject to X1=0, 1ᵀX=0 and X−P X Pᵀ=G_P for every P.

If inconsistent there is no realization. This includes cyclic rotations of the alphabet. The result concerns length two only. For a full finite group the equations are solvable for centered targets precisely when G_{PQ}=G_P+P G_Q Pᵀ. Necessity follows by subtraction and sufficiency by taking X the group average of the G_Q. That particular solution need not minimize rank.

**Proof.** Write J_ab=p(ab), μ_a=p(a) as a column, L_a=π M_a and R_b=M_b 1 as rows of L and columns of R respectively. Then J−μμᵀ=L(I−1π)R has rank at most d−1 and is centered. Invariance of μ implies dividing the centered pair matrix by λ gives a feasible X. Conversely factor a minimizing X=UV with r independent columns in U and r independent rows in V. Centering implies 1ᵀU=0,V1=0. In dimension r+1 take symbol blocks

    [ 1/k         √λ U_{a,:} ]
    [ √λ V_{:,a}      0      ].

Use the first coordinate as both endpoints. Their sum is the first-coordinate projection. Orthogonally conjugate this coordinate to normalized ones. At λ=0 every symbol matrix has constant entries 1/[k(r+1)], hence small positive λ gives strictly positive entries. Their sum is uniform stochastic, the marginal uniform and the pair law 11ᵀ/k²+λX. This proves sufficiency and the formula.

For an involution, split the centered space into its even and odd eigenspaces. A feasible G changes sign under conjugation by P, hence has only the cross blocks A and B. These force corresponding blocks of X to be A/2 and B/2. The minimum rank is max(rank A,rank B). Factor each prescribed block through that common width by zero padding. Stack the two left factors and concatenate the right factors in swapped order to complete the diagonal blocks. This reaches the lower bound from the prescribed submatrices. In contrast to ordinary reversal, this symmetry permits asymmetric cross-block ranks.

### Checks and limits

Run python3 diagnostics/check48.py using the standard library. The 476 checks count three witnesses, 81 letter maps, 64 triangle scores, 256 four-letter words under similarity and 72 ordered pairs for two swap constructions. The all-length equality follows algebraically. The checks are targeted consistency tests. Prior literature on hidden Markov identifiability, positive realization and matrix completion needs review. No external performance benchmark this round.
