# V88 · The adjacent-pair quotients for every alphabet

**Status.** Hand theorem for review. This is the linear algebra for [the oblique square bound](oblique.md). It generalizes [binarydual §§1–3](binarydual.md). No analytic estimate on a height or arithmetic assumption on a price is used.

## 1 · The input

Let $H=\mathbb Q^q$ and $V=\mathbb Q^d$, with $q,d\ge2$. Use the indexing of [binarydual](binarydual.md): $T_{ij}$ is a $d$-by-$d$ vertical matrix, with the full map $\mathbf T$ indexed by $(i,l)$ against $(j,k)$. Set $T_1=T$ and
$$
 (T_{a+1})_{ij}=\big((\mathbf T_a^{-1})_{ij}\big)^{\mathsf t}.
\tag{1}
$$
Call $N$ an available depth if the first $N$ full matrices are defined and invertible. This requires more than invertibility at the start. In particular swapping two nontrivial equal alphabets is invertible, while the next block transpose has rank one.

A rational $T$ reducing to the crossing wires $I$ modulo any prime has every depth. One can work in the ring of rationals with denominator prime to that prime. The determinant stays a unit and (1) still reduces to $I$. Alternatively use [the integral adjugate iteration](lean/V88/DualBlocks.lean). If the residue is the tensor product of two invertible matrices, lift their inverses entrywise and apply them on the two output legs first. The lifted matrices are invertible over $\mathbb Q$. This case thus gives exactly the same price conclusion.

## 2 · Products and relations

Let $P_m=T_1\star\cdots\star T_m$, where $\star$ is [horizontal composition](transverse.md) on independent vertical slots. Let $P_0$ be horizontal identity. The full matrix of each $P_m$ available through depth $N$ is invertible, as a product of invertible gates on the common horizontal space and their own vertical slots. For
$$
 \Omega=\sum_{i=0}^{d-1}e_i\otimes e_i
$$
we have $(T_a\star T_{a+1})_{ij}\Omega=\delta_{ij}\Omega$, by (1).

In $V^{\otimes m}$ quotient by the sum of the subspaces with $\Omega$ inserted in any two consecutive slots. Write $W_m$ for the quotient and $r_m$ for its dimension. Each vertical block of $P_m$ preserves the relations. Contracting the two consecutive operations on a relation just inserts horizontal identity between the remaining operations. Thus there is an induced operator $S_m$ on $H\otimes W_m$ and its full matrix is invertible by finite dimensionality. We have $S_0=P_0$ and $S_1=T$.

## 3 · A basis, with coefficients in the integers

Change basis by letter reversal $i\mapsto d-1-i$ in alternate slots. The relation at every adjacent pair becomes $\sum_i e_i\otimes e_{d-1-i}$. With a word denoting its basis vector, replace
$$
 (0,d-1)\ \longmapsto\ -\sum_{i=1}^{d-1}(i,d-1-i).
\tag{2}
$$
Each term increases in ordinary lexicographic order and there are finitely many words of fixed length. Thus recursive expansion terminates. The forbidden word cannot overlap itself, since $d-1\ne0$. At two distinct possible first replacements the pairs are disjoint, and the two replacements in either order give the same linear combination. Induction from the greatest word down shows that full expansion is independent of every choice. This also handles newly created occurrences touching the replaced pairs.

Consequently normal words, those avoiding $(0,d-1)$, form a basis. They span by reduction, and the linear normal-form map kills every inserted relation and is identity on normal words. In particular the reasoning needs neither division by a factorial nor a change of characteristic. Counting gives
$$
 r_0=1,\quad r_1=d,\qquad
 r_{m+1}=d r_m-r_{m-1}\qquad(m\ge1).
\tag{3}
$$
Indeed, a forbidden last pair occurs on extending a normal length-$m$ prefix precisely when its last letter is zero and one appends $d-1$. There are $r_{m-1}$ such prefixes, since one can always append zero. The sequence is positive and strictly increasing. For $d=2$ it is $r_m=m+1$.

## 4 · The same two block sizes at every available step

The quotient after imposing only the relations through the first $m$ slots is $W_m\otimes V$. Imposing the final relation as well gives $W_{m+1}$. The final-relation subspace is the image of the map from $W_{m-1}$ which appends $\Omega$ and projects the first $m$ slots. This is well defined since earlier relations still vanish. The kernel of the quotient map has dimension $d r_m-r_{m+1}=r_{m-1}$, so this gives an exact sequence
$$
 0\longrightarrow W_{m-1}\longrightarrow W_m\otimes V
     \longrightarrow W_{m+1}\longrightarrow0.
\tag{4}
$$
As in [the binary proof](binarydual.md), the first block of $S_m\star T_{m+1}$ acts by $S_{m-1}$ using the two-slot relation, and the quotient by $S_{m+1}$. This is a common triangularization for all horizontal entries. It holds for every $1\le m<N$ with no need for the next inverse beyond depth $N$.

This construction obtains new arrays and rank statements from the arithmetic input. The [geometric argument](oblique.md) still has to ensure that the different blocks can be used together. Rank on a single cut of $T$ by itself does not impose (4).
