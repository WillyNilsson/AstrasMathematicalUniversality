# Version 29 · A second obstruction and a map to the parity complex

Research draft for independent review. This note uses classical reciprocity, quaternion algebras and genus-one duality. It makes no claim of novelty or formal verification. The elementary argument in §2 is independent of the cohomological interpretation in §§3–5.

## 1. A curve missed by the first test

Write $C_D$ for the smooth projective model of $2y^2=x^4-D$, with D a nonempty squarefree product of primes congruent to 1 modulo 8. At infinity use coordinates $t=1/x$, $w=y/x^2$, so $2w^2=1-Dt^4$. The four simple branch points give a geometrically integral genus-one curve by the double cover and Riemann–Hurwitz. There are no rational points at infinity.

Each curve has points over every completion of the rationals. Over the reals take x large. At p dividing D, set x=1 and lift either simple root of $2y^2=1$ modulo p. At 2 take y=0 or 2 so that $D+2y^2$ is 1 modulo 16. One of 1,3 is a fourth root modulo 32, so strong Hensel lifting applies since the derivative has valuation 2. At every remaining prime the smooth genus-one reduction has a point by the Hasse–Weil bound, which lifts by smoothness.

The v28 test uses the signs $\eta_l=2^{(l-1)/4}\bmod l$ for primes dividing D. A negative product obstructs rational points. A positive product only passes that test.

**Example.** Take $p=73$, $q=89$ and

$$D=pq=6497=83^2-2\cdot14^2.$$

Both old signs are positive. Each prime is a square modulo the other. Yet $(83/73)=-1$ in Legendre notation. We will use this last sign to rule out rational points.

## 2. TANGENT-029 · An elementary second test

More generally assume $D=pq=a^2-2b^2$ with p and q distinct primes 1 modulo 8 and $(p/q)=(q/p)=1$. Squarefreeness implies a and b are units at p and q. We claim that $(a/p)=-1$ obstructs rational points.

A rational point gives coprime integers X,Z with $x=X/Z$ and integral $Y=yZ^2$, since the square of its denominator divides 2. Write $U=X^2$, $V=Z^2$. Then $U^2-2Y^2=DV^2$. Put

$$F=aU-2bY-DV,\qquad G=aU+2bY-DV,\qquad H=aU-2bY+DV.$$

Direct expansion gives

$$FG=D(U-aV)^2,\qquad FH=2(bU-aY)^2.$$

The line F=0 is tangent to the conic $U^2-2Y^2=DV^2$ at $[a:b:1]$. This is how the extra measurement arises.

At p, X must be a unit since otherwise $X^4-DZ^4$ has valuation one. The first identity and $F+G\equiv2aX^2\pmod p$ show exactly one of F,G is a unit. Replace Y by −Y if necessary so F is that unit. Then $(F/p)=(2a/p)=(a/p)$.

For any odd l outside p,q dividing F, Z must be a unit. If Z vanished modulo l, the first identity would force U to vanish too. Thus $H=F+2DV$ is a unit and the second identity gives even valuation of F. All remaining possible factors of F are −1, 2 and q, each a square modulo p. Consequently $(F/p)=1$, a contradiction.

| D | p, q | a, b | Old signs | Second sign |
|---:|---|---|---|---|
| 6497 | 73, 89 | 83, 14 | +, + | − |
| 7361 | 17, 433 | 97, 32 | −, − | − |
| 25769 | 73, 353 | 163, 20 | +, + | − |

These are sufficient obstructions. We give no converse when both tests pass.

## 3. EVAL-029 · The two Brauer evaluations

Write $(d,f)$ for a quaternion algebra over the function field. Normalize its local invariant as a bit, 0 for split and 1 for invariant 1/2. For odd l and a unit d, the Hilbert symbol is $(d/l)^{v_l(f)}$. For d=p and f a p-adic unit it is $(f/p)$. We use purity for the Brauer group of a smooth curve, and continuity of evaluation at local points. Values computed away from finitely many zeros and poles extend by continuity because those complements are locally dense on a smooth curve with local points.

**First class.** $A=(D,y)$ extends to the curve. At zeros of y the residue field contains a square root of D, namely $x^2$, and the poles have even order. At a local point normalize X,Z integral with at least one a unit, and put $Y=yZ^2$ on the affine chart. Replacing y by Y preserves the symbol. Away from 2D at an odd l, if Y is a nonunit then D is a square modulo l, since Z must be a unit. Otherwise both entries are units. At 2 and infinity D is a square. At l dividing D the valuation argument of §2 makes X,Y units. Euler's criterion applied to $(Y/X^2)^2=1/2$ modulo l gives $(Y/l)=\eta_l$. Hence the v28 test is the Brauer–Manin sum for A.

**Second class.** Under the hypotheses of §2 take $B=(p,f)$ with $f=ax^2-2by-D$. The degree-two map to the conic is $[U:Y:V]=[x^2:y:1]$. Write T for the pullback of its tangent point $[a:b:1]$ and I for the degree-two fiber at infinity of the x-map. The tangent line cuts twice the point on the conic, and V=0 pulls back to 2I. Thus $\operatorname{div}(f)=2(T-I)$, so B is unramified and extends. Local normalization replaces f by F up to a square.

- At the real place, 2 and q, the number p is a square.
- At any other odd l distinct from p, the unit or even-valuation argument for F in §2 makes B split.
- At p use F when it is a unit. Otherwise use G. The first identity shows the two symbols agree since $(p,D)_p=(p,pq)_p=1$ by $p\equiv1\pmod4$ and $(q/p)=1$. The unit in either case reduces to $2aX^2$. Thus **every** local point at p gives the same sign $(a/p)$, with no change of point necessary.

For 6497, the roots for $Y/X^2$ modulo 73 are 16 and 57. The normalized pair $(F/X^2,G/X^2)$ is $(0,20)$ or $(20,0)$ and 20 is a nonsquare. The local bits of A at 73 and 89 are (0,0), while those of B are (1,0). All other bits vanish. The sum for B is 1/2 in $\mathbb Q/\mathbb Z$. Global reciprocity therefore excludes rational points, and the Brauer–Manin set is empty. This calculation uses a single additional class and does not compute the full Brauer group.

## 4. PARITY-029 · The comparison map and its limitations

Fix a set S of r at least two places and an everywhere locally soluble curve C. Take the subgroup of $\operatorname{Br}(C)[2]$ whose classes have constant evaluation at each place and zero evaluation outside S. For a class b let $e_v(b)$ be its local bit. On the boundary of the simplex with vertex set S define the top cochain

$$c_b(S\setminus\{v\})=e_v(b).$$

This gives a homomorphism to $\widetilde H^{r-2}(\partial\Delta_S,\mathbb F_2)$. Every top cochain is closed. A ridge coboundary toggles two facets, and these pairs generate the even vectors. For r=2 use the augmented degree −1 differential. Thus the group is one-dimensional and evaluation on the fundamental cycle is

$$[c_b]\longmapsto\sum_{v\in S}e_v(b)\pmod2.$$

The map kills constant global Brauer classes in the subgroup by reciprocity. It is invariant under relabeling S. This construction records exactly the Brauer–Manin sum bit. It loses all other information about b and depends on a chosen set of places. Enlarging S can change the cohomological degree without changing the bit.

To relate this to actual compatibility, allow as candidate labels all even binary vectors on S. At v require the prescribed coordinate $e_v(b)$. Every proper subset is compatible by adjusting an omitted bit. The nerve is the full simplex for even parity and its boundary for odd parity. Hence the class on the fixed boundary is nonzero precisely when the actual parity nerve is the boundary. The labels model the reciprocity constraint alone. In particular removing a coordinate in this test does not assert existence of a rational point meeting the remaining local conditions.

For 6497 with $S=\{73,89\}$, A maps to zero and B to the generator in reduced degree zero. The curve has not changed. The chosen arithmetic test has changed.

## 5. PAIRING-029 · An explicit second torsor class

Here we use additional classical theorems. This section is a separate review target. It is unnecessary for the proof of nonexistence of rational points.

Let J be the Jacobian of the example 6497. Its curve class $\xi=[C_D]$ lies in $\mathrm{Sha}(J)$ by local solubility, is nonzero by §2 and has order two by the rational divisor I of degree two. Indeed the degree-two Picard torsor represents twice the degree-one class. Use the canonical principal polarization to identify J and its dual.

The divisor $E=T-I$ above is rational of degree zero with $2E=\operatorname{div}(f)$. Let $\chi_p$ be the quadratic character for $\mathbb Q(\sqrt p)$ written with values 0,1. The cocycle

$$\sigma\longmapsto\chi_p(\sigma)[E]$$

defines a class $\zeta\in H^1(\mathbb Q,J)[2]$ since [E] is rational and killed by 2. Lift it to the divisor cochain $\chi_p(\sigma)E$. Its coboundary is $2\chi_p(\sigma)\chi_p(\tau)E$, the divisor of $f^{\chi_p(\sigma)\chi_p(\tau)}$. This is the cyclic algebra cocycle representing B. In particular the image of ζ under the divisor connecting map has B as a lift.

**Local triviality needs duality.** Over each completion choose a local point O, identifying the curve with J locally. We use the standard local Tate pairing in its Brauer evaluation form. For a curve with a local point the degree sequence splits, and a class in $H^1(\mathbb Q_v,J)$ represented by a Brauer lift b pairs with the divisor class of P−O by $\operatorname{inv}_v(b(P)-b(O))$, up to sign. This is the local Tate–Lichtenbaum duality theorem for curves, with nondegeneracy on the cohomology side. Every local Jacobian point is represented in this way in genus one. Section 3 gives constant evaluation, hence $\zeta_v=0$. At the real place the character itself is trivial. Thus ζ belongs to $\mathrm{Sha}(J)[2]$.

By the homogeneous-space definition of the Cassels–Tate pairing, applied to ξ and ζ with the lift above,

$$\langle\xi,\zeta\rangle_{CT}=\sum_v\operatorname{inv}_v B(P_v)=1/2.$$

The sign convention does not affect a half. In that definition the locally trivial second class yields local constant Brauer lifts, and evaluation at any local point recovers those constants. Alternation for elliptic curves gives $\zeta\ne0,\xi$. Thus this argument yields a subgroup isomorphic to $(\mathbb Z/2)^2$ in $\mathrm{Sha}(J)$ without assuming finiteness. It gives no upper bound for that group.

Under the identification of $\{0,1/2\}$ with binary bits, the value of the pairing is exactly the value of §4's cochain on the fundamental cycle. This is a comparison through a pairing with a chosen second class. It does not identify the two cohomology groups or construct an injection of the full Tate–Shafarevich group.

### Sources and verification targets

- Bjorn Poonen and Michael Stoll, [The Cassels–Tate pairing on polarized abelian varieties](https://math.mit.edu/~poonen/papers/sha.pdf), §3.1, p. 6, for the homogeneous-space definition via divisors, a function-field lift and local constants. The introduction recalls alternation for elliptic curves.
- Stephen Lichtenbaum, *Duality theorems for curves over p-adic fields*, Inventiones Mathematicae 7 (1969), 120–136, is a reference for the local duality input. The precise specialization and compatibility conventions should be independently checked in review.

Run `python3 diagnostics/bridge29.py`. The finite checks cover three examples, the local identities modulo good primes up to 499 for 6497 and 199 for the others, lifts modulo $73^3$, and the parity quotient through nine places. They do not prove the all-place claims or check the Galois cohomology comparison. No assertion of originality is made. Priority and broader literature review remain pending.
