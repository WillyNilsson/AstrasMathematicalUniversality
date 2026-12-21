# V88 · Passing different digits of one symbol in opposite directions

[Statement](individual.md) · [Error and value estimates](tilebound.md)

**Source and change.** We use the decoding proof of [ATG Lemma 7.1][flux] on an **exact** boundary and the lattice of [ATG §8.2][grid]. In the source the tiles carry products of shared labels. Here each tile carries a finite abelian subgroup code. Its check carries the dual code. Reversing digits is important when neither side determines a whole port symbol. Every direction must use the **same wiring**.

## 1 · What an exact boundary gives

Let $B$ be an array over $K$ with nonempty support $\Omega$. Give its legs positions $x_j$ in the plane and alphabets of size $q_j$. Suppose in each open directional chamber there is a subset $I(v)$ of legs such that projection maps $\Omega$ bijectively to all words on those legs. The chambers come from finitely many lines through the origin. A leg can be one digit in a larger alphabet. Put $r_j=\log q_j$, $b=\log|\Omega|$. Then $\sum_{j\in I(v)}r_j=b$. For any homogeneous ordinary flat $H$ one has
$$
 H(B)\ \ge\ \int\sum_{j\in I(v)}r_j\langle v,x_j\rangle\,d\sigma(v),\qquad d\sigma=d\theta/2 .
\tag{1}
$$
Arbitrary nonzero coefficients on $\Omega$ are allowed. Here is the short specialization of ATG's decoding argument to one $H$.

Choose a polygon $P$ with these chambers as the interiors of its vertex normal cones, refining by coordinate lines if necessary. One can sum segments perpendicular to the lines. Use the same letter $P$ for its vertex set. Dilate it so $p\cdot v>x_j\cdot v$ for the maximizing vertex $p$ and every $j$ in every direction. Make one copy of each basis index near each vertex at $R p+x_j$. The coefficient of the word is retained just once. By subadditivity of $H$ in positions, the value is at most
$$
 R\Delta(P)b+H(B).
$$
Indeed at the first placement $Rp$ a common index of size $|\Omega|$ supplies the tensor, and at the second placement $x_j$ duplicate readings at the same site are free. The first claim uses only local maps, including the desired coefficient at one vertex. Subadditivity follows from convexity and homogeneity.

The $j$th symbol can now be read at every point of $A_j=RP+x_j$. Copy it also to $(R+1)p$ at the vertices where $j$ is incoming. By the [readable-label inequality][copy] this costs at most $r_j$ times the increase in half perimeter from adjoining those points to $A_j$. At a generic direction $v$ with maximizing vertex $p$ the difference of the two support functions tends to
$$
 1_{j\in I(v)}\langle v,p-x_j\rangle .
$$
It is uniformly bounded in $R$ since the new point at each vertex is a bounded distance from its old copy. The support function integral is half perimeter. Thus the sum of the costs tends to $\Delta(P)b$ less the right side of (1). At each outer pole decode the word, cancel its coefficient at one pole and erase the old indices. This gives a common label of value $(R+1)\Delta(P)b$. Subtraction proves (1). In this argument one takes $R\to\infty$ for **each fixed boundary**. No uniformity in its number of legs is needed.

## 2 · Two complementary decoders

Split every finite abelian alphabet into cyclic prime-power factors $A_j=\mathbb Z/p_j^{m_j}\mathbb Z$. Grouping and ungrouping at a site do not change any prices. First separate coincident sites by arbitrarily small perturbations, so all $x_j$ are distinct. We take limits after the proof at each fixed perturbed placement. Delete one-letter factors, treating an empty list as a scalar. Identify each factor with its dual by the ordinary character pairing, and put $D=C^\perp$.

Order the ports by decreasing $v\cdot x_j$, with $v$ generic. At port $j$ let
$$
 U_j=\{c_j:c\in C,\ c_i=0\text{ at all earlier ports}\}.
$$
Conditional on any allowed earlier symbols, the next symbol runs over one coset of $U_j$. Put $|U_j|=p_j^{s_j}$. In the base-$p_j$ expansion from least to most significant, the **low $m_j-s_j$ digits are determined**, and the high $s_j$ digits are arbitrary. Consequently all incoming high digits determine the word of $C$ bijectively. They contribute $a_j=s_j\log p_j$ at this port.

Decode the check word in $D$ in the **reverse** order. Its analogous subgroup $V_j$ is orthogonal to $U_j$. Indeed vectors realizing the two groups overlap in at most coordinate $j$. Also
$$
 \prod_j |U_j||V_j|=|C||D|=\prod_j |A_j|.
$$
Each factor is bounded by $|A_j|$, so equality holds in every factor. Thus $V_j=U_j^\perp$, and the check consumes $m_j-s_j$ high digits and outputs $s_j$ low ones. This argument uses the duality of finite groups to **count and orient symbols**. No character value is needed in the tensor entries.

On a connected port, match the check symbol to the **digit reversal** of the tile symbol. This is a fixed permutation for the port. It exchanges the high digits supplied to one decoder with the low digits produced by the other, for every possible $s_j$. The [finite-index Lean check](lean/V88/SplitDigits.lean) treats all splits of a word at once. The proof would not work in general with the identity permutation. For example $C=2\mathbb Z/4$ at a port has the same dual. Both consume a high bit and output a low bit. Without reversal the two free bits meet and the two constrained bits meet.

## 3 · The boxes and the support of the boundary

Use $r$ ports and the placement map $\pi:\mathbb Z^r\to\mathbb R^2$ given by $\pi(e_j)=x_j$. Place one tile at each center $o\in\{1,\ldots,R\}^r$, with its $j$th port at $\pi(o+e_j)$. Use one check at each $y$ in the union of the translates of the box by the $e_j$. All its ports are at $\pi(y)$. Connect its $j$th port to the corresponding tile port when $o=y-e_j$ is present, leaving all missing ports as exterior legs at the check. Contract by the reversal above. We may further relabel each tile port independently by arbitrary permutations **within each digit** and multiply by a sign depending on the entire symbol there. These operations preserve every high-low split. No uniform distribution is needed yet.

For each chamber take as incoming external digits precisely the high digits consumed by the corresponding checks. Every assignment of them extends uniquely. To see the absence of a circular dependency, a tile's output digits at $j$ depend only on tile inputs at strictly higher projection, never on its own input digits at $j$. The reverse rule holds for checks. A tile at $o$ sending to the check at $o+e_j$ can influence a tile at $o+e_j-e_k$ only when $v\cdot x_k>v\cdot x_j$. The new center has strictly smaller $v\cdot\pi(o)$. Thus one can process tiles in decreasing order, computing the needed outputs of each check as soon as its required inputs are available. At each tile decode its whole word from its incoming digits. Remaining exterior outputs follow by finishing the checks. The converse follows by reading the same recursion on a satisfying assignment.

This gives existence and uniqueness also for full boundary words in the support. No cancellation of two different interiors can occur. The exact boundary has coefficients $0,\pm1$. Arbitrary signs on the code and the additional port signs merely change the sign of the unique contributing term. All chamber bijections hold for this **one** boundary.

## 4 · Its value

Use $t=R^3$ independent copies of the box, retaining every external leg. Put $n=tR^r$, the number of tiles, and let $M$ be the number of checks per box. Then $M-R^r=O(R^{r-1})$. External log alphabet size is $O(n/R)$ and all positions lie in a disk of radius $O(R)$, without rescaling. In one box, the total incoming log size is $(M-R^r)\log|D|$. Indeed a port of type $j$ at a check uses $b_j(v)=\log |A_j|-a_j(v)$ of incoming data, and $\sum_j b_j(v)=\log|D|$.

Apply (1). In one box the integrand is the sum for all checks minus the occupied ports,
$$
 \sum_y\log|D|\,v\cdot\pi(y)
 -\sum_o\sum_j b_j(v)\,v\cdot(\pi(o)+x_j).
$$
The terms linear in $v$ integrate to zero by symmetry. What remains is $R^r w$. Hence the ideal boundary $B$ satisfies
$$
 H(B)\ge n w,\qquad
 \log\|B\|_1=O(n/R),\qquad
 \Delta(\text{boundary})=O(R)=o(n).
\tag{2}
$$
If the boundary is empty use a single scalar position. The upper bound $H(B)\le nH(Y)$ also follows directly by contraction. For plus signs [ATG Theorem A.1][code] gives $H(Y)=w$. For signs the proof uses only (2).

The function $w$ is continuous at coincident positions. Away from the finitely many new ties the sum over a tied group telescopes in the limit to its log projection gain times the common projection. The integrands are bounded locally. Thus arbitrarily small perturbations in §2 preserve the limiting formula. The tensor values are continuous in positions by wire movement. The entry and error hypotheses do not change with these perturbations.

[flux]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=23
[grid]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=28
[code]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=92
[copy]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=9
