# Version 39 · Minimal detectors, coverage and commuting operators

Draft for independent review, following [v38](https://github.com/WillyNilsson/AstrasMathematicalUniversality/pull/22). The algebra uses standard Koszul resolutions, tensor–Hom duality, trace duality and Krull–Schmidt. Section 4 uses classical interpolation and distance arguments. No claim of priority or formal verification.

## 1. DUAL-039 · A universal coefficient for a specified source

Let $R=k[x_1,\ldots,x_d]$ over a field with $d\ge1$. Let M be a nonzero finite-dimensional R-module, with commuting actions $T_i$. Write $U=M^*=\operatorname{Hom}_k(M,k)$ with transposed actions. We consider maps from a finite free resolution P of M to its shift with bottom in degree d, modulo homotopy. The test with finite-dimensional coefficient N returns the whole labelled induced map from top to bottom homology after tensoring over R with N. This is a particular top-degree problem, not a reconstruction claim for all chain maps.

**Claim.** U is sufficient. More generally a family of tests is sufficient exactly when every indecomposable type of U occurs as a direct summand in some member of the family.

### Reduction to a trace calculation

Take the Koszul complex of the commuting operators $x_i I-T_i$ on $R\otimes_k M$. It resolves M. Successive quotients substitute the corresponding $T_i$ for each variable and leave a free module over the remaining polynomial ring. At each step the next relation is injective by its leading coefficient, and evaluation gives the stated quotient by polynomial division. Inductively adjoining the relation via a mapping cone gives exactness in positive degrees. Equivalently one can work with any free resolution of length d by homotopy comparison, which survives tensoring.

The only component of a map in question is an entry from top to bottom, a polynomial endomorphism. Modulo target boundaries, evaluate its columns in M to obtain $A\in\operatorname{End}_k(M)$. The remaining homotopies add sums of $T_i B-BT_i$ by the source differential, with signs absorbed into B. Under the nondegenerate matrix trace pairing, the annihilator of this commutator span is precisely the simultaneous commutant. Hence the space of map classes identifies with $\operatorname{End}_R(M)^*$, and by transposition with $\operatorname{End}_R(U)^*$. This uses the full matrix trace pairing before passing to the quotient. No nondegeneracy of trace restricted to the commutant is required.

After tensoring with N, the top cycles are the tensors in $M\otimes_k N$ killed by all $1\otimes x_i-T_i\otimes1$. They identify with $u:U\to N$ R-linear. Bottom homology is $M\otimes_R N$, whose dual consists of $v:N\to U$ R-linear. A constant representative A sends a top cycle through $A\otimes1$ to the quotient. Evaluating with v gives
$$\operatorname{tr}_U(A^* v u).$$
Indeed in a basis $e_j$ the tensor is $\sum_j e_j\otimes u(e_j^*)$ and the scalar is $\sum_j (vu(e_j^*))(Ae_j)$. Thus the information from N is exactly the functional's values on products $vu$. When $N=U$, apply the observed map to the identity cycle and vary v. This one labelled output already determines the functional. It can contain many scalars.

## 2. MINIMUM-039 · Dimension, repetitions and limits

A family separates exactly when the span of all those products is $\operatorname{End}_R(U)$. The span is a two-sided ideal, so this is equivalent to containing the identity. An expression $1_U=\sum_j v_j u_j$ is precisely a splitting of U off a finite direct sum of the coefficient modules, repetitions allowed. By Krull–Schmidt for finite-length modules this is equivalent to the claimed type condition. Conversely, one can split each summand through a matching copy and sum the resulting projections.

Write $U=\bigoplus_i W_i^{m_i}$ for pairwise nonisomorphic indecomposables, all $m_i>0$. The exact minimum k-dimension of a single separating coefficient, when the **whole** induced map is available, is
$$\sum_i\dim_k W_i.$$
Take one copy of each. This is also the least sum of dimensions for a separating family. The smaller coefficient may need many input cycles. The identity-cycle shortcut used with U is a different cost unit. For $M=A^4\oplus k^2$ with $A=k[x,y]/(x,y)^2$ and k supported at the origin, the dimension drops from 14 to 4, using $A^*\oplus k$. The formula recovers the three-dimensional minimum from v38 for M=A.

**Input budget.** If the same N may be used on at most h chosen top cycles, the exact minimum dimension becomes
$$\sum_i\lceil m_i/h\rceil\dim_k W_i.$$
Indeed fixed cycles $u_1,\ldots,u_h:U\to N$ separate if and only if $1_U=\sum_j v_j u_j$ for some return maps. Necessity follows by duality because all observable functionals on the unknown are evaluations against sums of this form. Sufficiency follows by postcomposing the identity decomposition with any endomorphism. Equivalently the stacked map splits U off $N^h$. Krull–Schmidt now gives the bound and its attainment. For noiseless deterministic adaptive cycle choice, follow the zero transcript to get the same lower bound. For the dimension-14 example the minima at one, two, three and four cycles are 14, 7, 7 and 4. Thus a single input precludes any dimension reduction in this model.

For a finite source list use one copy of each type in the union of the duals. A universal finite-dimensional coefficient for unbounded sources is impossible already for $k[x]/(x^m)$ as m varies. Even bounded dimension need not suffice over an infinite field. The one-dimensional modules where x acts by different scalars are nonisomorphic. At a fixed origin in two variables use two-dimensional modules with x a nonzero square-zero Jordan block and $y=\lambda x$. An isomorphism forces the same $\lambda$, and indecomposability follows from the one-block x-action.

## 3. COVER-039 · Geometry of optimal tests

Let $C_j$ be the set of required types actually present in coefficient $N_j$. The minimum packet distance of a fixed plan is
$$D=\min_i\#\{j:i\in C_j\}.$$
Indeed any nonzero class differs from zero on at least one product through some $W_i$, since the span through all types contains the identity. Every packet containing that type detects the difference. Conversely tests missing a least-covered type do not separate by §2. Some nonzero class vanishes on all of them. Thus robust planning for b replacements and s erasures is the minimum-cost multicover with demand $2b+s+1$. Every set menu occurs by taking direct sums of the corresponding types. Counting packets and counting dimension give different optimizations. With unrestricted choice and additive dimension cost the minimum total is $(2b+s+1)\sum_i\dim W_i$ by incidence counting and repetition.

For example, with four types and all two-type tests, two packets suffice without errors. One arbitrary bad packet requires six fixed packets by counting twelve incidences, attained by tripling disjoint pairs. Five suffice with feedback by reading each disjoint pair twice and repeating the disputed pair. Correctness follows since the two disjoint pair tests together separate. Five are necessary. Along zero answers four packets are needed before each type has appeared twice. Until then an alternative class invisible on all packets missing the undercovered type can explain the transcript with one error. On the first packet completing double coverage choose such an alternative for a newly twice-covered type, using the full menu missing it to define the alternative. Reply with its value. Both possible inputs are still consistent with at most one error. This example assumes each packet supplies the full labelled test map.

### Direct finite checks

Over the binary field take the simple origin module, the two axis length-two blocks, A and its dual. These five are distinct indecomposables. The cyclic local modules are indecomposable by their local endomorphism rings, duality preserves indecomposability, and A and its dual have socle dimensions two and one. Duality swaps the last two and preserves the other types. For each of 55 source multisets of one to three blocks plus the dimension-14 example, against 31 nonempty detector subsets, the script builds the tensor differentials explicitly. It computes the rank of the responses to matrix units on the top kernel modulo bottom boundaries. It compares with the commutant dimension obtained by solving linear equations. All 1,736 sufficiency predictions agree. These checks do not prove the general criterion.

## 4. OPERATOR-039 · Independent full-matrix benchmark

**Question and baseline.** Recover every entry of an unknown linear operator F on a ten-dimensional rational vector space. One query returns the entire exact vector $F(v)$ on a chosen input. Compare ten standard basis queries, linear elimination given a known symmetry, and reconstruction using chains of that symmetry. The symmetry assumption is $FJ=JF$ for a known nilpotent shift J with four chains of lengths 4, 3, 2 and 1. J advances along each chain, killing its last vector. The chain basis is known. Costs are vector readings. No running-time comparison is intended.

**General rule.** For r chains with heads $g_i$ take
$$v(t)=\sum_{i=1}^r t^{i-1}g_i.$$
Any r distinct rational t recover the vectors $F(g_i)$ by interpolation. The remaining columns follow from $F(J^a g_i)=J^aF(g_i)$. Equivalently r arbitrary inputs suffice when their images span $V/JV$, by lifting the span through powers of J until it vanishes. If their images do not span, a nonzero functional annihilating the inputs and JV times a nonzero vector in $\ker J$ gives an invisible commuting operator. Thus spanning in the quotient is necessary and sufficient. The benchmark gives 30 free scalar parameters in the commutant, but the quotient forces four vector probes even though each output has ten coordinates.

With b arbitrary wrong output vectors and s erased outputs, $r+2b+s$ distinct t suffice by polynomial interpolation distance. Two different vector polynomials of degree below r agree at at most $r-1$ distinct inputs. The bound also holds against deterministic adaptive strategies as a lower bound. Erase the first s, answer zero on the next $r-1$, then choose the invisible nonzero commuting map just constructed for those inputs. For the next b readings answer according to that alternative and for the next b answer zero. Both scenarios remain possible along this same transcript. For unrestricted operators J can be taken zero with r equal to the full dimension.

| Model | Clean | One wrong vector |
|---|---:|---:|
| Unrestricted, optimal worst case | 10 | 12 |
| Known shift, repeat each of four heads three times when noisy | 4 | 12 |
| Known shift, mixed inputs | 4 | 6 |

The gain from ten to four comes from prior structure. The gain from twelve repeated readings to six uses mixed inputs under the same known structure. Classical polynomial interpolation provides this redundancy.

**Benchmark result.** For 17 deterministic rational instances, reconstruct the full matrix from four clean readings. Then use six, replacing the whole output at each of the six possible locations in turn by adding $(1,2,\ldots,10)$. All 17 clean and 102 damaged cases agree entrywise with the ten basis readings. The separate reference code builds the 100-variable commutation constraints from an explicit edge list, adds the four clean mixed readings one at a time and uses exact Gaussian elimination. The ranks are 70, 80, 89, 96 and 100. All 17 eliminated matrices match. The reference shares the query inputs and operators. The finite corruption tests vary the location with a fixed offset, while the proof treats arbitrary packet values.

**Negative control.** The mixed inputs have zero second coordinate. Adding a map that reads only that coordinate and writes it to the first changes the matrix without changing any mixed answer. This perturbation breaks commutation. Agreement on the mixed tests cannot certify the promise.

Run `python3 diagnostics/check_blocks39.py` and `python3 diagnostics/crosscheck39.py`. The latter checks all 100 entries of each clean operator independently of the interpolation routine. Suggested review order is the top-cycle trace calculation, multiplicities versus cost units, then the adaptive error lower bound.
