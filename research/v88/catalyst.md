# V88 · From a stabilizer state to an ordinary code by a reversible local operation

**Status.** Hand theorem with the [local permutation and phase step](lean/V88/Nine.lean) and [Fourier coefficient and cardinality](lean/V88/FourierCode.lean) checked separately in Lean. No priority claim. All logarithms are natural. [Prices and correlation](stabilizer.md) · [Loss at a prime](primegap.md) · [Examples and checks](phasechecks.md)

**What was already known.** For $\mathbb Z/d$ qudits, [Song and Cao, Corollary 1, Supplementary Note 1.4][sc] take the stabilizer labels as a classical code and obtain an unsigned code state with **twice the full entropy vector**. They also give the projection formula for code entropies. [OpenAI ATG Appendix A][atg] gives the geometric spectral value for unsigned abelian codes. We need an identity on the arrays themselves. Equal cut entropies alone do not authorize a change of basis or cancellation in a tensor price.

## 1 · Statement

At site $j$ use a finite abelian alphabet $A_j$. Set $A=\prod_j A_j$, $D=|A|$, and let $C\le A$ have size $c$. Let $Q:C\to\mathbb C^\times$ have $Q(0)=1$ and suppose
$$
 B(x,y)=Q(x+y)/(Q(x)Q(y))
$$
is a bicharacter, multiplicative in each variable. It is symmetric. All values are roots of unity, since the finite orders first bound the orders of $B$ and then of $Q$ by iterating the formula. Define the unnormalized arrays
$$
 \psi=\sum_{x\in C} Q(x)e_x,\qquad
 S=\{(x,\eta)\in C\times\widehat A:\ \eta|_C=B(x,\cdot)\},\qquad
 Y_S=\sum_{(x,\eta)\in S}e_{(x,\eta)} .
$$
Each site holds its part of both $x$ and $\eta$. The set $S$ is a subgroup of $\prod_j(A_j\times\widehat A_j)$ of size $D$. A shift of the support by a fixed element of $A$ is a local permutation.

**Conversion.** There is a product $U$ of local unitaries such that
$$
 U(\psi^{\otimes(1+2r)})=\psi\otimes
              \left(\frac{c}{\sqrt D}Y_S\right)^{\otimes r}.
\tag{1}
$$
One may take $r=4$ for **every** finite abelian alphabet, or $r=1$ for elementary binary alphabets. Thus for normalized inputs and outputs three qubit-state copies become one unchanged copy and one unsigned code state. In general nine copies yield one unchanged copy and four code states. There is no measurement, approximation or postselection. The extra copy on both sides is why [cancellation by additive prices](stabilizer.md) works even in even order. The proof makes no claim that these copy counts are minimal among local unitaries.

With unnormalized Fourier matrices replace $c/\sqrt D$ by $c$. In this version the forward changes are products of local matrices over cyclotomic integers, and each is invertible over the field. This distinction matters at primes dividing $D$.

## 2 · The coordinate change

Take $m$ the exponent of $A$ and work over $\mathbb Z/m$. One may use any positive common multiple. There exists an $r$ by $r$ matrix $P$ with $P^{\mathsf T}P=-I$. For $m=2$ take $r=1$, $P=(1)$. In general use Lagrange's four-square theorem $m-1=a^2+b^2+c_0^2+d^2$ and take
$$
 P=\begin{pmatrix}
 a&-b&-c_0&-d\\ b&a&-d&c_0\\ c_0&d&a&-b\\ d&-c_0&b&a
 \end{pmatrix}.
$$
The columns have square $m-1$ and distinct columns have inner product zero. Let $K$ be the lower triangular matrix of ones, diagonal included, and $\mathbf 1$ the column of ones. Thus $K+K^{\mathsf T}=I+\mathbf 1\mathbf 1^{\mathsf T}$. For a scalar slot $z$ and two lists $u,v$ of length $r$, put
$$
 t=u-Kv-z\mathbf 1,\qquad
 L(z,u,v)=(z+\textstyle\sum_i v_i,\ t+v,\ Pt).
\tag{2}
$$
Use these formulas on copies of any $\mathbb Z/m$-module, with no freeness assumption. Recover $t$ by applying $-P^{\mathsf T}$ to the last block, then recover $v,z,u$. Injectivity gives bijectivity on finite modules. These same formulas apply to the code $C$ and independently at each alphabet $A_j$, commuting with all the coordinate projections. Hence relabelling the basis by $L^{-1}$ locally changes a coefficient at a word $a$ into the coefficient at $La$, and maps the allowed words onto themselves.

For the ordinary dot product a direct expansion gives
$$
 \langle L(z,u,v),L(z',u',v')\rangle
       =zz'+u\cdot v'+v\cdot u'.
\tag{3}
$$
Indeed $t\cdot t'$ cancels against $(Pt)\cdot(Pt')$, the terms involving both $v,v'$ cancel by the identity for $K+K^{\mathsf T}$, and the linear terms in $z,z'$ cancel against those in the first slot. This is a **bilinear** identity. Checking squares alone would lose information modulo two.

## 3 · Why no unwanted phases remain

Compare two functions on $C^{1+2r}$,
$$
 Q_{\rm old}(z,u,v)=\prod_i Q\big((L(z,u,v))_i\big),\qquad
 Q_{\rm pair}(z,u,v)=Q(z)\prod_{i=1}^r B(u_i,v_i).
$$
Their polar bicharacters are equal. By (3), expanding $B$ through each integer linear combination on the left gives
$$
 B(z,z')\prod_i B(u_i,v'_i)B(v_i,u'_i).
$$
This is also the polar of the second function by symmetry. It is sufficient to compute exponents modulo $m$ on **$B$**. In particular $Q$ itself may involve fourth roots when $m=2$.

Thus $Q_{\rm old}/Q_{\rm pair}$ is a character. Extend it to $A^{1+2r}$ and factor it as a product of characters at the individual sites. Extension is elementary. To add a generator $a$ of order $b$ modulo the existing subgroup, pick a $b$th root of the prescribed value at $ba$. This gives a well-defined extension since every relation on the new generator has exponent divisible by $b$ modulo the subgroup. Iterate. A character on a product factors by restriction to its summands. Cancel these local characters by diagonal unitary maps. This yields exactly $\psi$ times $r$ independent copies of $\sum_{x,y\in C}B(x,y)e_{(x,y)}$.

## 4 · The Fourier step

On $y$ apply the product Fourier matrix with entries $\eta(-y)/\sqrt D$. At $(x,\eta)$ for $x\in C$ the resulting coefficient of one pair is
$$
 \frac1{\sqrt D}\sum_{y\in C}B(x,y)\eta(-y)
 =\frac c{\sqrt D}\,1_{\eta|_C=B(x,\cdot)}.
$$
This proves (1). Character extension also shows each $x$ has $D/c$ compatible characters, since the restriction map onto $\widehat C$ has that kernel size. This proves $|S|=D$, including degenerate $B$. The same unnormalized calculation works in an algebraically closed field of characteristic prime to $D$, using its own roots of unity. In characteristic zero all operations can be taken over a finite cyclotomic extension in the unnormalized formula.

## 5 · Why this covers stabilizer states

Use Pauli operators on the group basis in the convention $W(a,\eta)e_x=\eta(x)e_{x+a}$, allowing scalar phases. A pure stabilizer state is the unique common fixed line of a commuting group of such phased operators fixing the state, with no nonidentity scalar. The label group in $A\times\widehat A$ has size $D$. Indeed averaging the operators projects onto the common fixed space and only the identity has nonzero trace. Let the displacement projection have image $C$. Its kernel consists of $D/c$ diagonal labels, all in $C^\perp$ by commutation, hence exactly $C^\perp$. The diagonal equations force the support into one coset of $C$, and the displacements fill it with equal magnitudes. Shift this coset and divide by the coefficient at zero.

For $a\in C$ choose a phased operator with displacement $a$ and character $\eta_a$. It gives $Q(x+a)=Q(a)Q(x)\eta_a(x)$ for $x\in C$. Changing the lift does not change the restriction of $\eta_a$ to $C$. These restrictions multiply under addition of $a$. Thus the polar is the required bicharacter and the label group is exactly $S$. Conversely each pair in $S$ gives the fixing operator $Q(a)W(a,\eta_a)$, with the displayed action, so this is precisely the pure group-basis stabilizer class. Distinct basis and phase conventions just change the corresponding local bases or scalar representatives.

[sc]: https://arxiv.org/pdf/2610.18905v2#page=23
[atg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=92
