# Version 36 · Detecting chain maps and reading pairings with fixed references

Draft for independent review, following [v35](https://github.com/WillyNilsson/AstrasMathematicalUniversality/pull/19). These are arguments in specified observation models. No novelty or formal certification claim. The homological ingredients are standard. The two kinds of references below supply different measurements.

## 1. DETECT-036 · Which coefficient powers detect a map?

Let R be a discrete valuation ring with uniformizer $\pi$. Use bounded homological complexes of finite free R-modules with finite-length homology. Fix the source and target and observe the **induced maps** in all degrees after reducing the complexes modulo $\pi^r$, for selected positive integers r. This requires identified source and target homology modules at each depth. Knowing only their sizes or ranks of images is weaker.

Write $P_a(i)$ for the complex with R in degrees $i+1,i$ and differential $\pi^a$, for $a\ge1$. Each complex splits as a sum of these blocks up to contractible summands. Indeed the cycles and boundaries are free over a PID. Split each chain group over the image of its differential and put the inclusion of boundaries into cycles in Smith form. Their ranks agree by finite-length homology. Unit entries give contractible blocks. This splitting survives coefficient reduction, including the contracting homotopies.

### The invisible map from v35

Take $P_1(0)\to P_1(1)$ equal to the identity in degree one. Ordinary homology sees zero in all degrees. Reducing the complexes modulo $\pi$ makes both differentials zero, so degree-one homology sees the identity. Reducing modulo $\pi^2$ instead gives zero on homology again. The top cycles are multiples of $\pi$ and their images are boundaries. This is why using only a larger modulus can miss information.

### Block calculation

For source $P_a(i)$ and target $P_b(j)$ put $l=\min(a,b)$ and $u=\max(a,b)$. Only two target positions can have nonzero homotopy classes. Disjoint blocks have zero maps and when $j=i-1$ the chain condition forces the only possible component to vanish by injectivity of the target differential.

* For $j=i$, the bottom and top multipliers are $c\pi^{(b-a)_+}$ and $c\pi^{(a-b)_+}$, where $x_+=\max(x,0)$. The chain condition gives these expressions and homotopies change c by multiples of $\pi^l$. Ordinary homology detects c. After reduction at r the bottom map detects c up to precision $\min(b,r)-(b-a)_+$ and the top map up to $\min(a,r)-(a-b)_+$, truncating negative precisions at zero. Indeed the bottom target is modulo $\pi^{\min(b,r)}$ and a generator of top source cycles is $\pi^{(r-a)_+}$ modulo $\pi^r$. The better precision is $\min(l,r)$.
* For $j=i+1$, the common degree has multiplier c. Homotopies change it by $(\pi^a,\pi^b)=(\pi^l)$. This is the usual extension component. On reduced homology the generator $\pi^{(r-a)_+}$ maps to $c\pi^{(r-a)_+}$ modulo $\pi^{\min(b,r)}$. Hence the precision is
$$w_r=\max(0,\min(b,r)-(r-a)_+).$$
It equals l precisely for $l\le r\le u$. Outside this interval the nonzero class $c=\pi^{l-1}$ is invisible.

Here precision k means that two coefficients give identical maps exactly when congruent modulo $\pi^k$. For example, lengths 2 and 5 give extension precisions $1,2,2,2,2,1,0$ at depths 1 through 7.

### Exact criterion and optimal choice of depths

Attach interval $[l,\infty)$ to each same-position pair of blocks and $[l,u]$ to each extension pair. A multiset T of reductions determines every homotopy class of maps between the fixed complexes if and only if it meets every interval. Indeed the direct sum decompositions allow projection to each block of the observed map, and missing an interval hides its $\pi^{l-1}$ class. If ordinary homology maps are known exactly, omit same-position pairs.

Treat a whole labelled reduction (all induced maps at one sampled depth) as a single reading. With repeats, the exact minimum Hamming distance between distinct responses is

$$D=\min_I |T\cap I|,$$

counting multiplicity. For the lower bound choose any nonzero block of the difference. For equality take the last nonzero power of $\pi$ on a minimizing block alone. The empty family of intervals means there is only one possible map class. Recovery from b arbitrary replacements and s known erasures is possible precisely when $2b+s<D$, by the usual distance argument in §3. Repeated readings help only in a model that charges corruption separately per reading.

To minimize the number of readings, demand $k=2b+s+1$ hits per interval. Process by increasing right endpoint, adding just enough copies of that endpoint to reach k. Replace infinity by the maximum block length. To prove minimality, maintain an optimal solution containing the greedy multiset so far. For each deficit use spare points of that solution in the current interval. Moving them to its right endpoint preserves all later intervals that contained them. Earlier intervals are already covered by the fixed greedy points. This proves the claimed optimum.

**Worked example.** Put source blocks of lengths 2, 4 and 7 in degrees 0, 3 and 6 respectively (the degree refers to the bottom), and target blocks of lengths 5, 6 and 8 in degrees 1, 4 and 7. Only the three extension pairs contribute. Their intervals are $[2,5],[4,6],[7,8]$. Depths 5 and 8 meet all three. No single depth can meet the first and third. To correct one arbitrary bad reading with no erasures, take three copies each of 5 and 8. Six readings are necessary because the two disjoint intervals each need three.

**Fixed universal list for a bounded class.** For lengths bounded by M and all degree shifts allowed, depths $1,\ldots,M$ suffice. Every depth a is forced by the singleton interval of $P_a(0)\to P_a(1)$. Thus k copies of each give the exact universal cost $kM$ in this model. No finite list of finite coefficient powers works for unbounded lengths.

For objects alone, the reduced homology modules at depth M already determine the homotopy type within the bounded class. Each block contributes its cyclic module in two adjacent degrees. Starting at the bottom, subtract the preceding degree's already recovered original multiplicities from the reduced multiplicities. This recovers the block counts. Knowing the object types alone does not give the labelled map data required above.

## 2. FIXED-036 · Reuse one pairing reference

Let S be a finite abelian group killed by $n=p^m$ with a perfect symmetric or alternating pairing valued in $\frac1n\mathbb Z/\mathbb Z$. Use numerators modulo n. Assume v35 access to reductions for labelled subgroups in S plus a known reference. For combined group W and subgroup K the measurement supplied by that construction satisfies

$$|nH|=|W|/(|K|\,|\operatorname{rad}(K)|).$$

Indeed the adjoint has image $K^\perp$ and the forward map sends it onto $nH$ with kernel the restricted radical. We require this measurement as an input. Constructing it oneself can require the unknown pairing.

**Fixed form, varying vectors.** Take two orthogonal planes with basis $e_i,f_i$, zero self-values and $\langle e_i,f_i\rangle=1$ in numerator notation. Reverse values are dictated by symmetry type. At alternating type any desired off-diagonal numerator B is realized by $e_1,e_2+Bf_1$. At symmetric type with odd p, realize the matrix with diagonal A,C and off-diagonal B by
$$e_1+(A/2)f_1,\qquad e_2+Bf_1+(C/2)f_2.$$
For symmetric type at two append a single orthogonal unit vector g of self-value one. Choose $u,v\in\{0,1\}$ with parities A,C and solve $2a=A-u^2$, $2c=C-v^2$ modulo n. Use
$$e_1+af_1+ug,\qquad e_2+(B-uv)f_1+cf_2+vg.$$
Direct expansion gives the prescribed matrix. Projection onto the e-coordinates is the identity in every case. Thus graph generators formed by adjoining these vectors to labelled source elements always generate a free subgroup of the expected rank over $\mathbb Z/n$. Negate the candidate matrix when choosing the reference values to measure cancellation. The same reference form works for all entries and candidates at fixed exponent and symmetry type. No minimal rank claim is made.

**Reading more than equality.** For a diagonal entry x and a candidate c, the cyclic restricted radical has size $p^v$ for $v=\min(m,v_p(x-c))$, taking $v=m$ at equality. For an off-diagonal entry first cancel the two known diagonals exactly. The resulting two-by-two off-diagonal block has radical size $p^{2v}$. Therefore each image-size reading gives the number of matching base-p digits starting with the least significant digit.

For a scalar ranging freely modulo $p^m$, the exact worst-case adaptive cost in this valuation query model is $m(p-1)$. Try up to $p-1$ choices of each next digit, inferring the remaining choice if necessary. Conversely an adversary keeps a common prefix and all unexcluded next digits with arbitrary suffix. A query disagreeing earlier gives no new information. A query matching the prefix can be answered by excluding just its proposed next digit until one choice remains. The suffix is still unrestricted. Repeat for m digits. This lower bound does not apply to joint matrix queries or a scalar already constrained by other data.

For comparison, a fixed nonadaptive list needs $p^{m-1}(p-1)$ queries. In each class modulo $p^{m-1}$ at most one element can go unqueried, since two omitted siblings have identical answers. Querying all but one in each class suffices. Distinct omitted elements then have different prefixes and a query from one of those classes separates them.

## 3. OBSERVE-036 · Observability and its relation to Yoneda

Fix a small family of test objects P in a locally small category. The restricted Yoneda functor records the sets $\operatorname{Hom}(P,X)$ with their precomposition maps. It distinguishes parallel maps exactly when for each $f\ne g:X\to Y$ some $u:P\to X$ has $fu\ne gu$. This is the standard separating-family condition, equivalently faithfulness. It does not by itself give fullness or reconstruction of objects. Full faithfulness of restricted Yoneda is a stronger density condition. Ordinary Yoneda uses all test objects, including X itself.

For the free complexes of §1, $H_i(C/\pi^r C)$ is naturally represented in the homotopy category by $P_r(i-1)$. Explicitly a chain map has top vector $x\in C_i$ and bottom vector y with $dx=\pi^r y$. A reduced cycle lifts to such an x and y is unique by torsion-freeness. The equation implies $dy=0$. Changing x by a boundary plus $\pi^r z$ changes y by $dz$ and is precisely chain homotopy. Thus the intervals compute faithfulness for this particular restricted Yoneda family when all shifts of a depth count as one reading.

More generally, on any specified set of candidate objects or maps with comparable labelled observations, define D as the least number of coordinates differing between distinct candidates. Coincident words mean $D=0$. Uniform recovery is possible exactly for $2b+s<D$. Distinct words outside that bound can be confused by erasing up to s disagreements and splitting the remaining changes between the two words. Inside the bound, two compatible candidates would differ on at most $2b+s$ coordinates, impossible. This is classical minimum-distance reasoning. Its mathematical content in a specific application lies in identifying the coordinates, computing D and proving access to the tests. Section 1 does this for coefficient reductions. Section 2 instead uses adaptive scalar comparisons with a fixed auxiliary form.

## Reproduction and priorities

Run `python3 diagnostics/observe36.py`. The finite checks compute cycle generators and boundary sets over integer residue rings, compare interval multicover to brute force, expand reference matrices, and compare scalar query costs with a minimax search. They do not prove the general results. First review the interval endpoints, natural representing shift and corruption unit. Then review the symmetric reference at two and the scope of the scalar lower bound. Literature comparison should separate standard Smith decomposition, representability, interval covering and coding facts from the particular combination proposed here.
