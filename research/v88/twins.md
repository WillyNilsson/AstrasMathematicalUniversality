# V88 · Exact full recovery classifies the whole graph

TWINS-088. This strengthens the exact part of [the chain test](chain.md). The [Lean files](lean/README.md) check the equations at the first interface, the obstruction on the six pairs in every positive power, and the converse construction in block coordinates. Identifying the equations with the physical sites and reindexing an arbitrary regular graph are hand arguments.

**Suppose a nonempty finite bipartite graph has the same positive degree $M$ at every vertex on both sides.** Use the exact chain model of [chain §1](chain.md) with full dimension at both endpoints. The graph admits a chain of some positive length with exact recovery on every output word and some invertible updates if and only if it is a disjoint union of complete $M$ by $M$ components. If so, every length works over every field. This is an existence assertion about the updates. It does not cover every prescribed collection of matrices.

A single complete rectangle somewhere in the graph is insufficient. Take the disjoint union of one complete $2$ by $2$ square and the six unequal pairs. The rectangle bound in [chain §5](chain.md) vanishes. The exact test here still rules out the union. Whether the stronger all-components conclusion holds for limits of chains is a separate question.

## 1 · What goes into the formal statement?

Use two copies of a set $I$ of size $M$. Write each initial label as $(x,y)$ with $x$ its row and $y\in I$ enumerating choices in the row. Write each next label as $(v,i)$ with $v$ its column and $i\in I$ enumerating choices in the column. This relabeling preserves the information available to both observers. In particular seeing the entire first pair is enough to use $y$, while seeing the first row alone is not.

Write $\operatorname{row}(s,j)$ for the $j$-th neighbor of the target column $s$. Require this to be an injection for each $s$. Fix any complete target suffix as in [chain §2](chain.md). [Tail.Output](lean/V88/Tail.lean) asks for an identity for every first center label $e=(s,j)$, every test $u$ on the initial endpoint, and every tested column and row $s',r$ at the first two observers. The left side is
$$
 \sum_{a=(x,y),\ b=(v,i),\ t}
 (A u)_a\, c_{abe}\, q_{xvy}(s')\, k_{xbt}(r)\, w_{bt}.
$$
The required value is $C_e u$ if $(s',r)=(s,\operatorname{row}(s,j))$ and zero otherwise. Here $C_e$ is injective, $A$ is an arbitrary linear map, $c,q,k$ are arbitrary scalars, and $w_{bt}$ is a vector at the final endpoint. The label $t$ in this display ranges over all hidden input labels after $b$. It may have just one value. After fixing $a,b,t$, the first center and first observer give $c,q$. Multiply all the remaining scalar factors into $k$. They see at most $x$ from $a$, even when the first row and next column are produced jointly. The final endpoint can use the last input, contained in $(b,t)$. This proves the claimed inclusion of the physical model.

The formal reduction [Tail.exact](lean/V88/Tail.lean) replaces $\sum_t k_{xbt}(r)w_{bt}$ by **one arbitrary vector** $p_{xvi}(r)$, retaining all cancellations. [Exact](lean/V88/Interface.lean) uses this more permissive form, called `V88.Join.Exact` in Lean. The final space can be larger than the initial one.

## 2 · Why every neighborhood must repeat

A pair of columns with identical neighbor sets are called twins. Count the column itself. Here is the dimension argument of [Exact.twins](lean/V88/Interface.lean).

1. If $Au=0$, then every $C_eu=0$, so $u=0$. The initial endpoint has the full dimension, hence $A$ is invertible. Fix $x$ and take $u_y$ dual to input $(x,y)$ by applying $A^{-1}$ to its coordinate vector. Absorb $x$ into the notation.
2. At fixed $y$ the $NM$ vectors
   $$
   e_s\otimes e_{\operatorname{row}(s,j)}\otimes C_{sj}u_y
   $$
   lie in the span of $q_{vy}\otimes p_{vi}$. Both lists have $NM$ elements. The targets are independent. In fact, they remain independent when we combine **all** $y$, since each $C_{sj}$ is injective. Consequently both spans at fixed $y$ agree and the combined source list is independent too. In particular $\{p_{vi}:i\in I\}$ and $\{q_{vy}:y\in I\}$ are each independent for each $v$.
3. Suppose $q_{vy}(s)\ne0$. Taking the column $s$ component in the fixed-$y$ equality gives
   $$
   \langle p_{vi}:i\in I\rangle
   = \langle e_{\operatorname{row}(s,j)}\otimes C_{sj}u_y:j\in I\rangle .
   $$
   Indeed the left side is contained in the right and has dimension $M$. Its row support is exactly the neighborhood of $s$. The **same** left side applies for every column hit by any of the $q_{vy'}$ at this $v$.
4. Every column $s$ is hit at each fixed $y$, since some target there is nonzero. Choose such a $v$. All $M$ independent functions $q_{vy'}$ are supported on the twin class of $s$, so the class has size at least $M$.

In the regular graph, a common row neighbor has degree $M$, so this class has size exactly $M$ and exhausts all the neighbors of that row. This applies to every row in the common neighborhood. Each class and its neighbors therefore form a complete component.

For the six pairs in $n$ copies, two different ternary columns disagree in some coordinate. One can choose a row unequal to the first in every coordinate and equal to the second in that one coordinate. Thus all classes have size one and $M=2^n$. [six_tail](lean/V88/Tail.lean) checks the contradiction for every nonempty finite index type and every coefficient field. It needs all first labels for just one fixed suffix.

## 3 · Why complete components suffice

Give the components a cyclic group of labels $H$, and give both sets of positions within a component a cyclic group $I$ of order $M$. Use $a=(h,i,j)$ and $b=(h',i',j')$ for consecutive inputs in component, row, column order. Set the center output to
$$
 d=(h+h',\,i+i',\,j+j').
$$
The row observer knows the components and both rows, and the column observer knows the components and both columns. At a shared site the two outputs can simply be formed together. Given $d$ and $a$, the next label $b=d-a$ is unique and the rule is a permutation between state spaces. Each first input and output word determines the entire hidden path. Its endpoint update is the composition of these permutations.

[Squares.works](lean/V88/Squares.lean) checks the actual single-interface sum in coordinates, for arbitrary finite abelian groups of indices and every field. Iterating the reversible rule is the hand argument above. No field characteristic is used in the addition of the labels.

## 4 · Boundary and handoff

The proof needs the full **initial** dimension to invert $A$. With a smaller dimension the tests $u_y$ need not exist, even if the dimension loses only one. A reduced terminal rank, smaller targets or extra chains can invalidate the span equalities. These remain possible approaches to the [original price](relay.md). In particular the exact obstruction is not a price separation.

For a new test, separate restrictions that use a fixed map at every interface from those where the later observers can combine several steps. A promising question is how much information about the individual $y$ can be recovered when only a subspace of the input tests is available.
