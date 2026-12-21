# V88 · Exact integer certificate for the passage to blocks

The proof in [blocks](blocks.md) has two tasks. First we need a finite statement about integer vectors. Then we need to show that the data of the two comparison problems meet its hypotheses for every prescribed error and rate. The first is proved in Lean. The second is a hand argument.

## 1 · What is proved

Let $i$ index finitely many blocks, each with a nonempty finite coordinate set $X_i$ of size $D_i$. Fix integer target vectors $x_i$, cheap lists $R_i$ and exceptional lists $A_i$. Require $A_i$ to span $\mathbb R^{X_i}$ and $\|b\|_2\le B_i$ for $b\in R_i$, with $B_i\ge0$. At each block require

$$
z\in\mathbb Z^{X_i},\quad \|z\|_2\le q_i,\quad z\perp R_i
\quad\Longrightarrow\quad z\cdot x_i=0,\qquad q_i>0.
$$

Fix an integral multilinear assembly rule $P$. Its output at $y\in Y$ is
$$
P(v)_y=\sum_{a\in\prod_i X_i} P_{a,y}\prod_i v_i(a_i).
$$

Choose a family $\mathcal H$ of subsets of the blocks. A finite list of integer output vectors $U_j$ must contain in its **integer span** every $P(v)$ with $v_i\in A_i$ on some $s\in\mathcal H$ and $v_i\in R_i$ elsewhere. A different list may be used for each choice of parameters.

Take any positive integer modulus $m$. Put
$$
M=m\sum_{a,y}|P_{a,y}|,\qquad \delta_i=3D_i^3/q_i .
$$
Require for every $s\notin \mathcal H$
$$
M\prod_{i\in s}\delta_i\prod_{i\notin s} B_i<1.
\tag{1}
$$

Then **for every integer $a$** there are integers $k_j$ with $0\le k_j<m$ and integers $w_y$ such that
$$
\left|aP(x)_y-\sum_j k_j (U_j)_y-mw_y\right|
\le |Y|^3+\sum_j|(U_j)_y|\qquad(y\in Y).
\tag{2}
$$

[`Block.approximate`](lean/V88/Congruence.lean) proves (2) with unrestricted coefficients. [`Block.reduce`](lean/V88/Threshold.lean) reduces them to the stated interval without increasing the error. The same file gives a useful rule when $M\le e^k$, $B_i=e^{b_i}$ and $\delta_i\le e^{b_i-d_i}$. It suffices to cover all sets $s$ with $\sum_{i\in s}d_i\le k+\sum_i b_i$. In particular the lengths and exponents can vary.

## 2 · Why the finite statement works

* [`Lift`](lean/V88/Lift.lean) projects modulo the real span of the cheap vectors. AAC's transference lemma writes the target in the span of integer lifts with projected length at most $\delta_i$. The additive group version even works in the absence of discreteness. [`Integer`](lean/V88/Integer.lean) identifies the dual of the ordinary integer lattice and handles spanning lists instead of requiring a lattice basis.
* [`Amplify`](lean/V88/Amplify.lean) chooses the smallest number of lifts that produces a nonzero evaluation of a multilinear form, all other entries being cheap. Changing the lifts by members of the cheap spans preserves the value, by multilinearity and minimality. Replace those lifts by their projections. The value is still a nonzero integer. The product of the new norms times the operator norm must therefore be at least one.
* [`Congruence`](lean/V88/Congruence.lean) pulls a test $z$ with $|z_y|\le m$ back through $P$. The real operator norm is at most $M$. If $z$ kills the prescribed list, the preceding paragraph forces it to kill the assembled target by (1). The conclusion follows from AAC's integer congruence theorem. The bound by the sum of absolute coefficients is coarser than the Euclidean estimate in the hand proof. Both suffice because that sum, before multiplication by $m$, is bounded exponentially in the total length, independently of the required precision.

In [blocks §3](blocks.md) the arrays of structure constants are obtained by multiplying integral basis vectors and reordering tensor indices. The list $U$ is formed by multiplying every assembled image by each integral basis element and taking integer coordinates. The product of any chosen basis elements is an integral combination of the basis. This gives exactly the integer-span requirement. In (2) take $a=2^{Ln}$ and $m=2^{(L+c)n}$. The resulting coefficient and error bounds are those in §4 there after division by $a$. The Lean theorems use the assembly table and lists as inputs. They do not construct these data from the definitions of tensors over arbitrary number fields.

## 3 · Why testing only cheap products can fail

At two blocks take cheap vectors $u=(N,1)$ and $v=(N+1,1)$, $N\ge2$, and the target $x=(0,1)$ at each. In either block, every integer functional of Euclidean norm at most $N$ killing the cheap vector is zero. Yet
$$
f(p,q)=p_1 q_2-p_2 q_1+p_2 q_2
$$
has coefficients bounded by one, kills $(u,v)$ and gives one at $(x,x)$. The cancellation is $N-(N+1)+1=0$. Testing one block at a time in combination with the other block's cheap vector exposes this form. In particular (1) involves both a testing radius and the size of the cheap generators. In the tensor application the latter growth rate is independent of the requested testing radius.
