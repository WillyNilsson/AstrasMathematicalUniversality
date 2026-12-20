# Version 30 · Several obstruction bits on one Jacobian

Proof draft for independent review. This note uses classical isogeny descent, the Cassels–Tate pairing and modularity. The matrices are explicit proposed lower-bound certificates. Neither novelty nor Lean verification is claimed.

## 1. MATRIX-030 · The rank test

Write Sha for the Tate–Shafarevich group. Fix one elliptic curve E over the rationals. For a list of classes in $\mathrm{Sha}(E)[2]$, encode the Cassels–Tate values 0 and 1/2 by bits. The resulting alternating matrix has binary rank at most the dimension of their span, by bilinearity. Rank r therefore certifies at least $2^r$ elements, with no finiteness hypothesis. Repeating measurements on just one torsor gives only one row, of rank at most one.

In v29 each bit was a sum of local invariants. For a fixed finite set of at least two places supporting the local evaluations, put each place's bit on the opposite facet of the simplex boundary. Coboundaries generate all even vectors, so evaluating the top cohomology class on the fundamental cycle gives exactly the sum bit. Here we retain the labels of both arguments of the pairing. Computing binary rank after evaluation uses the arithmetic identification of the arguments on the same E. A count of nonzero simplicial classes alone does not give the rank bound.

## 2. TWISTS-030 · Putting the rows and columns on the same curve

Let D be the product of a nonempty list of distinct primes congruent to 1 modulo 8, pairwise quadratic residues. Put $D=uv$ with u either 1 or a prime in the list. Use the smooth projective models

$$C_u:\quad 2y^2=u x^4-v,\qquad H:\quad z^2=t^4-4D.$$

The four simple branch points give genus one. At odd primes outside 2D the smooth reduction has a point by Hasse–Weil, which lifts. At primes dividing v use x=1 and at primes dividing u use x=0. The residue equations have nonzero y by the hypotheses, so Hensel applies. At 2 take y=0 or 2 to make $(v+2y^2)/u$ congruent to 1 modulo 16. One of 1,3 is a fourth root modulo 32 and strong Hensel lifting applies. At the real place take x large. Thus all the indicated $C_u$ are everywhere locally soluble.

The substitution $X=2(z+t^2)$, $Y=2tX$ identifies H with $Y^2=X^3+16DX$, isomorphic by scaling to $E_D:Y^2=X^3+DX$. The inverse on the open chart uses $t=Y/(2X)$. The involution $(t,z)\mapsto(-t,-z)$ acts by $X\mapsto16D/X$, $Y\mapsto-16DY/X^2$, translation by the unique nonzero rational point T of order two.

Over $\mathbb Q(\sqrt{2u})$ identify $C_u$ with H by

$$t=\sqrt{2u}\,x,\qquad z=2\sqrt{2u}\,y.$$

Changing the square root acts by the translation above, so the Jacobian descends unchanged. Write $z_d$ for the cohomology class of the cocycle $\sigma\mapsto\chi_d(\sigma)T$, where the quadratic character takes values 0,1. The curve class is $[C_u]=z_{2u}=z_2+z_u$. Here $z_1=0$. Consequently $z_2$ and every $z_p$ in the prime list are locally trivial by taking the indicated sums. This establishes local triviality before using any pairing computation.

## 3. Evaluating a rectangular table

For each u supply a primitive integer solution $(a,b,c)$ to

$$ua^2-2b^2=vc^2.$$

The exact triples used below are in the companion script. In homogeneous notation put $U=X_0^2$, $V=Z_0^2$, $Y_0=y Z_0^2$ with $x=X_0/Z_0$, so $uU^2-2Y_0^2=vV^2$. Define

$$F=uaU-2bY_0-vcV,\quad G=uaU+2bY_0-vcV,\quad L=uaU-2bY_0+vcV.$$

Expansion gives

$$FG=D(cU-aV)^2,\qquad FL=2u(bU-aY_0)^2.$$

**Divisor class.** On the conic in $[U:Y_0:V]$ the line F=0 cuts twice $[a:b:c]$. Pull this point back to a degree-two divisor P on $C_u$ and write I for the fiber at infinity of the x-map. For $f=ua x^2-2by-vc$ we have $\operatorname{div}(f)=2(P-I)$. The class of P−I equals T. Indeed the conic map has involution $(x,y)\mapsto(-x,y)$ and the x-map has involution $(x,y)\mapsto(x,-y)$. Over an algebraic closure, after choosing an origin, each involution sends a point Q to the sum of its degree-two fiber minus Q. Their composition thus translates by the difference of the fiber classes. It is $(-x,-y)$, the translation already identified with T.

For each prime p in the list, lift the cocycle defining $z_p$ to the divisor cochain $\chi_p(\sigma)(P-I)$. Its coboundary is the divisor of $f^{\chi_p(\sigma)\chi_p(\tau)}$. This is the cyclic algebra cocycle of the quaternion $(p,f)$. By the homogeneous-space definition of the Cassels–Tate pairing its summed local invariant is $\langle[C_u],z_p\rangle$. We use the canonical principal polarization, under which the unique nonzero rational two-torsion point corresponds to the same point on the dual. A sign convention has no effect on values killed by two.

**Local calculation.** At a local affine point normalize $X_0,Z_0$ to be integral with at least one unit. F differs from f by a square factor. It suffices to work on the dense open where all factors used are nonzero, since the divisor identity gives an unramified class and evaluation is continuous.

- At 2, infinity and every prime dividing D other than p, the number p is a square.
- At an odd prime l outside D, a nonunit F cannot have both G and L nonunits. Otherwise all three products $aU,bY_0,cV$ vanish modulo l. Each of the two conic points has at least two nonzero coordinates by primitivity and the nonzero diagonal coefficients, making this impossible. Either product identity therefore gives even valuation of F. The symbol splits since p is a unit.
- At p dividing v, a and $X_0$ are units. For a, divisibility would force p to divide b and then c by squarefreeness, contradicting primitivity. The same argument applies to the local coordinates. At p dividing u the corresponding units are c and $Z_0$. Thus exactly one of F,G is a unit. Either can be used since $(p,D)_p=1$ by reciprocity and the residue hypotheses. The unit reduces to $2uaX_0^2$ when p divides v and $-2vcZ_0^2$ when p divides u.

It follows that the bit $M_{u,p}$ equals 0 for a square and 1 for a nonsquare modulo p of the following unit.

$$\begin{cases}ua & p\mid v,\\-vc & p\mid u.\end{cases}$$

**Review reference.** Poonen and Stoll, [The Cassels–Tate pairing on polarized abelian varieties](https://math.mit.edu/~poonen/papers/sha.pdf), §3.1 p. 6, for the divisor lift and local constants. Alternation on elliptic curves is recalled in the introduction. The class identification and the prime-by-prime evaluations above are the arithmetic review priorities.

## 4. Square matrices and finite certificates

Order the generators as $z_2,z_{p_1},\ldots,z_{p_k}$. Put $M_{1,p}$ in the first row after the initial zero. For row i of the lower right block take $M_{p_i,p}+M_{1,p}$, since $[C_{p_i}]+[C_1]=z_{p_i}$. Complete the first column by symmetry over the binary field. The lower block's symmetry and zero diagonal are checked, not imposed.

For D=388841 the prime list is 17,89,257. Triples in row order are (647,122,−1), (−45,76,1), (31,−152,−3), (−41,214,15). The resulting matrix is

$$\begin{pmatrix}0&0&1&0\\0&0&1&1\\1&1&0&0\\0&1&0&0\end{pmatrix}.$$

| D | Binary rank | Implied lower bound on the size of Sha[2] |
|---:|---:|---:|
| 388841 | 4 | 16 |
| 572022828577 | 6 | 64 |
| 6547227293718514441 | 8 | 256 |
| 1698968809946830170076259857 | 10 | 1024 |

The script verifies the prime and residue hypotheses, primitive conic triples, and every binary kernel vector. PARI/GP qfsolve found triples, but verification only needs integer arithmetic. These are four separate groups. The ranks cannot be added across examples. A singular matrix would not prove dependence, since a class could pair trivially with just the selected list.

## 5. MISSED-030 · A curve passing both earlier tests

Take $D=16769=41\cdot409=131^2-2\cdot14^2$. For $C_1:2y^2=x^4-D$ the two v28 quartic signs are both −1, giving positive product. For the v29 tangent with $(a,b,c)=(131,14,1)$ both Legendre symbols of 131 are +1. Thus the original sum and both prime tangent tests vanish. This does not exhaust the Brauer group.

Nevertheless a rational affine point would give

$$ (X,Y)=(2x^2,4xy)\quad\text{on}\quad E':Y^2=X^3-4DX.$$

Here X cannot vanish over the reals on the quartic. At infinity one would need $2w^2=1$. The curve E' is 2-isogenous to $E_D$ by quotienting by (0,0). Its rational torsion is exactly the identity and (0,0). Direct good-reduction counts at 3, 5 and 17 give 4, 8 and 10. For each prime part use the reductions away from that prime, yielding the bound two. Rank zero therefore rules out a rational point on $C_1$.

**Computational rank inputs.** PARI/GP 2.17.2 returned [0,0,4,[]] for ellrank on $E_D$ and [0,0,2,[]] for E'. Both rank upper bounds are zero. The following separate analytic calculation uses the conductor and root number from the same package, so it is only partly independent. It does not use a BSD leading coefficient assumption.

For $E_D$, ellglobalred and ellrootno gave $N=64D^2=17996759104$ and sign +1. By modularity and the weight-two functional equation

$$L(E_D,1)/2=\sum_{n\ge1}a_n e^{-n\pi/(4D)}/n.$$

The script uses the following coefficient rules. At 2 and primes dividing D reduction is additive (also recorded in the conductor computation). For odd good primes 3 modulo 4 pair x and −x in the character sum. At good primes $p=i^2+j^2$ with i odd and j even, first compute the trace of $y^2=x^3-x$. The classical Gaussian CM trace formula gives one of $\pm2i,\pm2j$. Its order is divisible by eight since it has full rational two-torsion over the residue field and (0,0) halves there by the two-descent criterion (1 and −1 are squares). Thus the trace is the unique choice $\pm2i$ congruent to $p+1$ modulo 8. For $x^3+Dx$ the trace modulo p is this base trace times $(-D)^{(p-1)/4}$. Expand the character sum by Euler's criterion. Only the degree p−1 term survives, with coefficient proportional to $D^{(p-1)/4}$. Hasse's bound selects the centered representative for $p\ge17$ and direct counts agree at 5 and 13. Use multiplicativity and the usual prime-power recurrence. All 400000 terms matched PARI ellan in the recorded run, using a digest of the comma-separated decimal integers.

Using $3.14159265358979323846<\pi<3.14159265358979323847$, bound the positive exponential by its degree-five series and a geometric remainder, then invert. Propagate powers with outward integer rounding at scale $10^{22}$. The absolute tail after M terms is at most $2q^{M+1}/(1-q)$ for $q=e^{-\pi/(4D)}$, since $|a_n|\le d(n)\sqrt n\le2n$. The exact rational lower bound from M=400000 exceeds 2.6065 for the half-value. The analytic-rank-zero theorem of Gross–Zagier and Kolyvagin now gives rank zero, subject to the stated inputs and implementation. This proves nonexistence by a different method. It does not supply an explicit additional Brauer representative.

**Which direction is missing?** In this two-prime example the three selected classes $z_2,z_{41},z_{409}$ have a zero first pairing row. The curve class $z_2$ is nonzero by the rank calculation.

In fact the three classes are independent. If a nonempty product d of 2,41,409 gave a trivial $z_d$, some geometric point Q on $E_D$ would satisfy $\sigma Q-Q=\chi_d(\sigma)T$. Then 2Q is rational. Rank zero and rational torsion $\{O,T\}$ on $E_D$ leave only two possibilities. For the torsion assertion, good-prime counts are identical on isogenous curves. If $2Q=O$, the only possible nontrivial character comes from interchanging the two remaining two-torsion points with coordinates $x=\pm\sqrt{-D}$, impossible for positive d. If $2Q=T$, every conjugate equals Q or $Q+T=-Q$, making its x-coordinate rational. Translation by T sends x to D/x, giving $x^2=D$, also impossible.

Using PARI's [ellrank documentation](https://pari.math.u-bordeaux.fr/dochtml/html/Elliptic_curves.html#ellrank), the reported rank-zero output for $E_D$ gives 2-Selmer information corresponding to four independent order-two factors and no longer 2-primary cyclic factors. Under these computational inputs and finiteness from analytic rank zero, the Cassels–Tate pairing on that 2-primary part is nondegenerate. A partner detecting $z_2$ must therefore lie outside the span of the three selected classes. The quotient by the selected span has dimension one under those inputs. Every class in the other coset pairs nontrivially with $z_2$. Finding an explicit representative remains open in this note.

## 6. Reproduction

Run `python3 diagnostics/matrix30.py`. PARI/GP is optional for repeating the external inputs. In a clean GP session run the following commands. For the digest join the resulting coefficient vector's entries with commas, without brackets, whitespace or trailing newline.

```gp
default(parisize,128000000)
D=16769; E=ellinit([D,0]); F=ellinit([-4*D,0]);
print(ellrank(E)); print(ellrank(F)); print(ellglobalred(E)); print(ellrootno(E))
print(ellan(E,400000))
```

The Python checks certify arithmetic identities and finite matrix ranks under the displayed formulas. They cannot establish the cohomology comparison or implementation correctness. Independent proof review, literature assessment and formalization remain pending.
