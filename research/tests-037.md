# Version 37 · Adaptive observations, two-variable coefficients and a grid benchmark

Draft for independent review, following [v36](https://github.com/WillyNilsson/AstrasMathematicalUniversality/pull/20). The aim is to distinguish a useful prediction from a repackaged standard calculation. The grid example checks a known mathematical object by independent methods. No priority claim or formal certification.

## 1. SEPARATE-037 · What makes a family of tests sufficient?

Fix X and Y in an additive R-linear category over a commutative ring. Suppose $M=\operatorname{Hom}(X,Y)$ is nonzero of finite length as an R-module. A labelled test i returns $L_i(f)$ for an R-linear map on M. For restricted Yoneda one can take the entire induced map on morphisms from a test object, or group several such maps into a single packet. Noise is charged per packet. Answers must be comparable in fixed coordinates.

For a finite test multiset T the minimum distance is
$$D(T)=\min_{S\subset M\ \mathrm{simple}}\sum_{i\in T}\mathbf1_{L_i(S)\ne0}.$$
Indeed any nonzero difference z generates a module containing a simple submodule S. A test killing z kills S. Conversely every nonzero element of S generates S and attains its support. Thus a plan corrects b arbitrary packet errors and s erasures precisely when every simple direction is seen at least $2b+s+1$ times. The usual distance proof erases up to s disagreements and divides the rest between the two candidates. This includes coinciding responses at distance zero. The statement concerns separation of parallel maps. It does not imply full faithfulness or identify objects in an arbitrary category.

Over a local ring the simple directions are the lines in the socle (elements killed by the maximal ideal). Testing just a basis can fail. The single functional $(x,y)\mapsto x+y$ sees both coordinate vectors and misses $(1,-1)$. The finite-length reduction works without a block decomposition. The cheaper interval and rectangle descriptions below use additional structure.

**Noiseless adaptive lower bound.** For the full unknown module M, follow a deterministic strategy on zero. Its queried maps must have zero common kernel, since a nonzero common kernel element would produce the same transcript. Therefore adaptive and fixed optimal worst-case costs agree without noise. This conclusion can fail for a restricted candidate list or nonlinear responses. The valuation comparison in v36 is nonlinear.

## 2. ADAPT-037 · When feedback saves readings

Suppose tests cover subsets of independent components. On each covered component the reading decodes its entire value. Each component has a nonzero change invisible to every test outside its cover. Components can be projected separately in a correct packet. Let $\tau_k$ be the fewest tests with repetition covering every component k times. Without feedback the optimum is $\tau_{2b+s+1}$ by the distance argument. Each repeated reading must be independently charged, so a systematic fault repeated without budget cost lies outside this model.

**Adaptive lower bound.** At least $\tau_{b+1}+b+s$ readings are necessary. Spend s erasures first. Follow zero answers until a $(b+1)$-cover would first be completed. Before that time an invisible-outside change of an undercovered component could explain the transcript with at most b errors. At the completing query pick such a component, which has exactly b previous hits. Starting with that query, answer according to its changed input for b readings. This prefix still fits zero with at most b errors and the changed input with b earlier errors. One more reading is necessary. For $b=0$ the ordinary cover argument suffices.

**One error, arbitrary set systems.** The optimum is $\tau_2+1+s$. Run a two-cover, repeating erased tests. If the decoded values agree within each component they are correct. Otherwise every component exhibiting a disagreement was covered by the same bad packet. Choose a test covering all disputed components, which exists because that packet's test is in the menu. A fresh nonerased reading is correct since the error has been spent. This repairs all disputes at once. Malformed packets may first be mapped to default values.

**All error budgets for intervals.** For intervals let q be the maximum number of pairwise disjoint intervals. The usual right-endpoint algorithm chooses q points meeting all intervals. The successive intervals causing a choice are disjoint, proving equality. Hence $\tau_k=kq$. Assign each component to a chosen point meeting it. At each point continue until some decoded tuple for its assigned components has appeared $b+1$ times. That tuple is correct, and every nonerased extra reading beyond $b+1$ there is charged to a wrong tuple. Summing gives exact costs

$$C_{\rm adaptive}=(b+1)q+b+s,\qquad C_{\rm fixed}=(2b+s+1)q.$$

The hypotheses hold for v36's coefficient blocks with known splittings. Its intervals $[2,5],[4,6],[7,8]$ have q=2. With one error the fixed cost remains six. Feedback reduces this to five. Read depths 5 and 8 twice each and resolve a disagreement at its depth. The finite minimax check separately tests the binary projection game. For full coefficient maps the lower bound uses the last visible digit and the upper bound uses the full decoded block.

## 3. BOX-037 · Where a single depth fails

Work over $R=k[x,y]$ for a field k. Use the tensor product over k of two length-one free resolutions with differentials $x^a$ and $y^c$ in degrees 1 to 0. Denote the resulting free resolution of $R/(x^a,y^c)$ by $P_{a,c}$. Put the target $P_{b,d}$ two degrees higher. The only possible chain map entry is from the source top to the target bottom. Any polynomial f works. Homotopies add exactly the ideal $(x^a,y^c,x^b,y^d)$ by the two differentials. Hence the unknown class belongs to

$$M=k[x,y]/(x^{\min(a,b)},y^{\min(c,d)}).$$

Reduce both complexes modulo $(x^r,y^s)$ and observe the induced homology map. Top cycles are the ideal generated by $x^{(r-a)_+}y^{(s-c)_+}$ in the reduction, since both source powers must annihilate them. Bottom target homology is the quotient by $x^{\min(b,r)},y^{\min(d,s)}$. Thus the observed map determines the product of f with that generator in this quotient. Monomials remaining after multiplication are distinct. All coefficients survive precisely in the rectangle

$$[\min(a,b),\max(a,b)]\times[\min(c,d),\max(c,d)].$$

Outside it, the top corner monomial $x^{\min(a,b)-1}y^{\min(c,d)-1}$ vanishes. It spans the socle from §1. For a finite list of independent blocks place successive source bottoms five degrees apart with their paired targets shifted by two, eliminating all cross maps. This realizes arbitrary finite families of positive integral rectangles. This is a result for these free resolutions, with no assertion that arbitrary two-variable complexes split this way.

**Failure of equal depths.** For $a=b=1,c=d=2$ take $f=y$. It is nonzero modulo $(x,y^2)$ and invisible at every $(r,r)$. The test $(1,2)$ detects it. The failure concerns the ideals $(x^r,y^r)$, not all possible single-parameter filtrations.

**Failure of the interval cost formula.** Use the rectangles
$$
\{1\}\times[1,2],\quad \{1\}\times[2,3],\quad [1,2]\times\{1\},\quad [1,2]\times\{3\},\quad \{2\}\times[1,3].
$$
Their intersection graph is a five-cycle. At most two are disjoint in a pairwise disjoint family, but three points are required to hit all five. At most two rectangles contain any point. Each edge has a point meeting its endpoints. Using all five edges once covers each vertex twice, and three edges can meet every vertex. Thus $\tau_1=3,\tau_2=5,\tau_3=8$ by counting incidences and combining the first two covers. With one error and no erasures the exact costs are eight fixed and six adaptive. The independent minimax test uses only binary values and the actual incidence menu.

## 4. GRID-037 · A check against a known problem

Consider the ordinary four-by-four square grid graph with unit edges and one corner designated as sink. Its sandpile group is the cokernel of the reduced integer Laplacian L. For any modulus q, homomorphisms from this group to $\mathbb Z/q$ correspond to harmonic labellings with the sink fixed to zero because L is symmetric. The sink equation follows from the zero sum of all Laplacian rows. This tests reconstruction from **counts** of homomorphisms, distinct from observing the maps in §1.

The standard matrix-tree theorem gives the group order. An integer determinant calculation yields $100352=2^{11}7^2$. Separately, the Laplacian eigenvalues of the path on four vertices are $0,2-\sqrt2,2,2+\sqrt2$. Pairwise sums give the grid spectrum by the Kronecker sum. The product of its nonzero eigenvalues divided by 16 gives the same order.

**Reconstruction without Smith form.** Choose the three top-row values other than the sink. Each row's equations force the next row uniquely since the downward edge has coefficient −1. Test the final row. The largest search below has only $16^3=4096$ trials. For the 2-part query depth one first. Then minimize the largest possible remaining candidate cell, breaking ties toward smaller depth. This chooses depths 1, 4, 3 on the actual counts, reducing 56 possibilities to 10, then 2, then 1. This online rule is separate from the minimax calculation below.

| Modulus | Harmonic labellings | Logarithm in the base prime |
|---:|---:|---:|
| 2 | 8 | 3 |
| 8 | 256 | 8 |
| 16 | 1024 | 10 |
| 7 | 49 | 2 |

For primary lengths $a_i$, the logarithm for $p^r$ equals $F(r)=\sum_i\min(a_i,r)$ by counting images of each cyclic generator. At two there are three factors. Exactly two reach length four since $F(4)-F(3)=2$. The remaining one has length two by $F(3)=8$. The longer two sum to nine and therefore have lengths four and five. At seven both factors have length one. Aligning factors from the largest end gives

$$\mathbb Z/4\oplus\mathbb Z/112\oplus\mathbb Z/224.$$

The independent script constructs the matrix by a Kronecker sum and uses SymPy's integer Smith normal form. All three factors match. The methods share the Laplacian model. There is no general speed claim against Smith form.

**A quantitative extension of the counting exercise.** Suppose only the order $p^N$ is given and a query returns a single exact $F(r)$. The minimum fixed list for all types has $\lfloor N/2\rfloor$ depths. To see sufficiency, successive differences up to that depth count factors reaching each depth. At most one factor can exceed it, so any leftover length extends a longest factor. For $N=1$ the type is already known. For necessity, at each $1\le r\le\lfloor N/2\rfloor$ compare $(r,r)$ with $(r-1,r+1)$, dropping zero and appending $N-2r$ ones on both sides. The profiles differ only at r. Thus even allowing arbitrary deeper queries cannot skip r in a uniform fixed list. Under independent packet errors and erasures each such r must be sampled $2b+s+1$ times, and that suffices by majority.

For N=11 there are 56 partitions. The fixed optimum is five. The diagnostic computes an exact adaptive worst-case optimum of four by recursively partitioning candidates by each informative query, taking one plus the smallest worst child cost, with singleton cost zero. Depths at least 11 are constant. The particular grid type is certified by three queries, and exhaustive comparison shows no two can certify it. This distinguishes uniform fixed cost, worst-case adaptive cost and a certificate for one outcome. They count oracle calls, with no weighting for the modulus or computational cost.

## Reproduction and limits

Run `python3 diagnostics/tests37.py` for standard-library tests. Run `python3 diagnostics/crosscheck37.py` separately with SymPy (tested with 1.14.0) for Smith form and spectral checks. The minimax games allow one arbitrary wrong packet. Every valid binary answer is considered. Invalid answers can be replaced by a fixed valid answer. Dominated projection tests can be simulated by projecting a larger answer at the same cost. The monomial loops test top-cycle multiplication and the corner witness for lengths and depths one through four.

The matrix-tree theorem, structure theorem for finite abelian groups, interval piercing, separating families and minimum-distance principle are standard inputs. No literature priority assessment has been made. Review the adaptive adversary, the componentwise decoding requirement and the restricted class of two-variable examples before using the arguments elsewhere.
