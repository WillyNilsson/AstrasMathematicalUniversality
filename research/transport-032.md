# Version 32 · Prescribing the last sign and transporting pairing layers

Draft for independent review. This follows v31 ([PR 15](https://github.com/WillyNilsson/AstrasMathematicalUniversality/pull/15)). The first argument depends on its proposed local and variation formulas. The second is finite group theory. The third uses external arithmetic inputs. No formal certification or priority claim.

## 1. MATRIX-032 · All labelled alternating matrices

Take $N=p_1\cdots p_k$ as in v31, with distinct primes 1 modulo 8 that are pairwise quadratic residues. Allow $N=1$. Let $l$ be a new prime splitting completely in $K=\mathbb Q(i,\sqrt2,\sqrt{p_1},\ldots,\sqrt{p_k})$. On $E_D:y^2=x^3+Dx$ for $D=Nl$, write $z_d$ for the quadratic character of d times $(0,0)$ in cohomology. Use bits for the Cassels–Tate pairing on the locally trivial classes.

**Proposed conclusion.** Every alternating binary matrix on the ordered list $z_2,z_{p_1},\ldots,z_{p_k},z_l$ occurs for infinitely many such l, assuming the v31 formulas. For singular matrices this concerns labelled entries only. A radical vector could encode a relation, an untested partner, or divisibility in the ambient group.

### Which bit was missing?

V31 controls all pairs on the old list and $[z_{-1},z_{p_i}]$ independently, using square roots of elements of norm $q$ times a square in $\mathbb Q(\sqrt d)$ for each edge $(d,q)$. As $z_{-1}=z_l+\sum z_{p_i}$, the latter bits determine the entire last column except $[z_2,z_l]$ and the zero diagonal. For this final bit take a primitive old triple

$$2a^2-b^2=2Nc^2,\qquad \gamma=b+a\sqrt2.$$

For $N=1$ take $(1,0,1)$. Exclude primes dividing $2Nc$. As in v31 choose $\beta=B+A\sqrt2$ of norm $l C^2$ with primitive triple and C coprime to odd primes dividing $2Nc$. Multiplication gives new coefficient $a'=aB+bA$ up to removal of powers of two. This follows since at odd divisors of c the multiplier is invertible, and at odd divisors of C the old element is invertible. Such powers of two leave square status at l unchanged.

**Key observation.** A is a square modulo l. Indeed $l\nmid A$ since otherwise the norm equation forces l to divide B and C too. For every odd prime r dividing A, C is a unit at r by primitivity, so $l=(B/C)^2$ modulo r. Reciprocity gives $(r/l)=1$. The factors −1 and 2 also have positive sign. Consequently with $s=B/A$ modulo l we have

$$s^2=2,\qquad (a'/l)=((b+a s)/l).$$

By the v31 tangent formula the missing pairing is precisely the nonsquare bit of γ at l. Both roots give the same answer because the norm $-2Nc^2$ is a square modulo l.

### Independence

The conjugate-root multiplier for $\sqrt\gamma$ is $u=c i\sqrt2\prod_i\sqrt{p_i}$, with $u^2=\gamma\bar\gamma$. The flip of $\sqrt2$ sends the added root to $\pm u/\sqrt\gamma$. The flip of i fixes it up to sign and negates u. Thus the commutator of the two flips negates the root, while fixing every v31 auxiliary root since no old edge has endpoints −1 and 2. This also rules out $\sqrt\gamma\in K$. All flips extend since the compositum is normal by the conjugation rules.

Old commutators might also negate the new root. Multiply each such commutator by this extra one to cancel the unwanted sign. This yields all independent signs over K, central by the same root formulas. Chebotarev gives infinitely many primes realizing each pattern after the finite exclusions. This completes the conditional argument.

With 17 and 89 fixed, the script checks 64 distinct matrices from primitive triples. It also checks the last sign separately with $\gamma=-32-45\sqrt2$. Counts by rank 0, 2 and 4 are 1, 35 and 28. These are counts of distinct matrices, without any sampling or density inference.

## 2. FILTER-032 · A transformation rule for every layer

Let G,H be finite abelian p-groups with perfect alternating pairings into $\mathbb Q/\mathbb Z$. Let $f:G\to H$ and $g:H\to G$ be adjoints with both composites multiplication by p, as for the maps on finite primary Sha groups of dual degree-p isogenies. Write $K=\ker f$ (unrelated to the field in §1), $V_j=G[p]\cap p^{j-1}G$, $K_j=K\cap V_j$ for $j\ge1$. On $V_j$ use $b_j(x,y)=\langle X,y\rangle$ for $p^{j-1}X=x$. The choice drops out since y is divisible by the same power. Lifting both entries proves alternation. Write $R_j$ for the radical of the restriction to $K_j$, including its intersection with deeper layers.

**Identity.** For every $j\ge1$,

$$|p^jH|=\frac{|p^{j-1}G|}{|K_j|\,|R_j|}.$$

Proof. Perfect duality gives $gH=K^\perp$ by taking annihilators. Hence $p^j H=f(p^{j-1}K^\perp)$. The index of $p^{j-1}K^\perp$ in $p^{j-1}G$ is $[G:K^\perp+G[p^{j-1}]]$, equal to $|K_j|$ by taking annihilators.

It remains to identify $K\cap p^{j-1}K^\perp$. A lift X of $x\in K_j$ can be adjusted by $G[p^{j-1}]$ to annihilate K precisely when it annihilates $K_j$. Indeed the characters of K induced by that adjustment subgroup have common annihilator $K\cap p^{j-1}G=K_j$. Finite duality makes them exactly all characters trivial on $K_j$. Thus the intersection is $R_j$. Dividing by the kernel gives the identity.

With $h_j=\log_p|p^jH|$, the exact number of cyclic summands of order $p^j$ is $h_{j-1}-2h_j+h_{j+1}$. The formula supplies every term from $h_1$ onward. For $h_0$ one still needs the total size, for instance from $|H|/|G|=|\ker g|/|K|$. Extra elementary paired planes killed by g and missed by f explain why that input matters.

**Same kernel size, different depth.** Take G elementary of dimension four, with two standard symplectic planes. For K the entire first plane, project onto the second and embed it by multiplication by p in $H=(\mathbb Z/p^2)^2$. Take g to reduce modulo p into the second plane. With standard pairings these are adjoint and satisfy the composites. Here $|pH|=p^2$. Instead take K spanned by the first vector of each plane. Take $H=G$ and let f project onto the second vector in each plane, g onto the first. Now $|pH|=1$. Both examples have identical source, target size and kernel dimensions. They differ in the restricted pairing on K. These are abstract examples, without an assertion of arithmetic realization.

## 3. LIFT-032 · Explicit endpoints for 2742b

Use the models and computational inputs of v31 §4. Denote the 2-primary groups for 2742b1 and 2742b2 by G and H. With the earlier rank, finiteness and descent inputs they are single paired planes of respective exponents $2^e,2^{e+1}$ with $e\ge2$. The map f from the first curve to the second has image inside $2H$ by exponent. Section 2 gives $|2H|=|G|/(|K||R_1|)$, so K is zero. Consequently f identifies G with $2H$, and g is onto with kernel $H[2]$. In particular the first group's order-two classes map bijectively to the second group's order-two classes.

### Two specific classes

For $E=$ 2742b2, run PARI/GP 2.17.2

```
E=ellinit([1,1,0,-169869321,-852229595835]);
print(ellrank(E)); print(elltors(E));
C=ell2cover(E); print(vector(3,i,C[i][1]))
```

Use [ell2cover](https://pari.math.u-bordeaux.fr/dochtml/html/Elliptic_curves.html#ell2cover) as an external Selmer basis computation, retaining its covering maps. Its first quartic $24x^4+45149x^2+21233664$ has the point $(0,4608)$. Since rank is zero and rational torsion has order two, the Kummer image has dimension one, accounted for by that first basis vector. Thus the two remaining smooth projective quartics represent a basis U,V of $H[2]$ under these inputs.

$$U:\ y^2=(49x^2+44x+292)(80x^2+72x+477)$$
$$V:\ y^2=12x^4+45149x^2+42467328.$$

Both polynomial discriminants are $2^{25}3^5 457^2$. At 2, 3 and 457 respectively use homogeneous coordinates $(1,12),(3,1),(2,1)$ for U and $(1,1),(9,1),(0,1)$ for V. The script tests the local square conditions. Smooth reduction and Hasse–Weil cover other finite primes, and positive leading coefficients give real points. These local checks alone cannot prove independence.

### What lifting them would give

For ANY $e\ge2$ above, the equations $4X=U$, $4Y=V$ have 16 choices each in H. Every solution has exact order eight. Their reductions as generators of $H[8]/H[4]$ are independent. If $e=2$, the two lifts give a basis of H and their pairing is an odd multiple of $1/8$ by perfection. Multiplying Y by a suitable odd unit normalizes the pairing to $1/8$ without changing V. Exactly 64 of the 256 ordered choices give this value, since odd units act freely and transitively on the four primitive pairing values. The earlier note 18 used the additional absolute order input $|H|=64$ for this case. Without it, if $e>2$, the restriction to $H[8]$ has smaller pairing exponent and normalization to $1/8$ is impossible.

In the exact case the intermediate partners $gX,gY$ form a basis of G with pairing $1/4$ after normalization, by adjointness and $fg=2$. Their doubles are the unique preimages of U,V under f. Thus an explicit 4-descent on the first curve has fixed target classes even before one chooses lifts on the second.

**Open construction.** The quartics are order-two endpoints. No equations for X,Y or for the intermediate torsors have been obtained. A concrete next test is to construct locally soluble 4-coverings on the first curve, verify their doubled images under f, then solve the dual-isogeny lifting problem. Any claimed order-eight model should come with maps or cocycles certifying its quadruple and independent local checks.

## Reproduction

Run `python3 diagnostics/transport32.py`. The table uses PARI qfsolve triples for the diagonal forms $(d,-1,-4D/d)$. The kernel check enumerates all subspaces of binary and ternary four-space for exponent lists $(1,1,1,1)$ and $(1,1,2,2)$, comparing direct image and intersection counts to the proposed formula. It tests the finite-group calculation separately from the arithmetic inputs. Review the dependency on v31 first, then the restricted radical and the Selmer basis interpretation.
