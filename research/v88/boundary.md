# V88 · The jump from one state per row to two

BOUNDARY-088. Hand constructions for [the single linear join](states.md). They attain the first [deletion threshold](puncture.md) and approach the second. All maps use only zeros and ones. The tuples of three symbols below use the cyclic order specified in §2.

## 1 · A construction using permutations

Write $G=(\mathbb Z/3)^n$, $N=3^n$, $D=\{1,2\}^n$ and $M=2^n$. There is an input edge $(x,y)$ exactly when $y-x\in D$. Use a surjection $\chi:D\to\{0,\ldots,l-1\}$. The states are
$$
w_{(x,y)}=e_{x,\chi(y-x)}
$$
of total dimension $Nl$. Choose permutations $\pi_j$ of $G$, one per color $j$. For each column $h$, let $S_h$ contain the rows required by the target columns $\pi_j(h)$ for any $j$. Choose injections $f_h:S_h\to D$.

For a target $(r,s)$ require that the $l$ colors
$$
\chi(f_{\pi_j^{-1}(s)}(r))\qquad (0\le j<l)
\tag{1}
$$
are all distinct. These data suffice. Given inputs $a=(x,y)$ and $b=(u,v)$ form $h=x+v$. The second observer returns column $\pi_{\chi(y-x)}(h)$. The first returns the unique row $r$ with $f_h(r)=v-u$ or the zero vector if none exists. These use only the permitted local information.

Given $a$ and target $(r,s)$, select the single $b$ with
$$
j=\chi(y-x),\quad h=\pi_j^{-1}(s),\quad v=h-x,\quad u=v-f_h(r).
$$
It is an edge and gives both desired reports. Use the indicator of this selection at the center. For this fixed target the state update is
$$
(x,j)\longmapsto(h-x-f_h(r),\,\chi(f_h(r))).
$$
By (1) the new color recovers $j$, whence $h$ and $x$. This defines the required permutation $C_{(r,s)}$ on states and proves the full identity for every input.

## 2 · Two colors at density exactly three quarters

Let $n\ge3$. Number the first three positions $0,1,2$ cyclically. Put
$$
i(h)=h_0+h_1+h_2\pmod3,\qquad
\sigma(h)=h+e_{i(h)}.
$$
This is a permutation since $i(\sigma(h))=i(h)+1$. Use $\pi_0=\mathrm{id}_G$ and $\pi_1=\sigma$. Write $D_h=h+D$. Retain the rows in column $h$ given by
$$
F_h=D_h\cap (D_{\sigma^{-1}h}\cup D_{\sigma h}).
$$
The predecessor and successor change different positions, so $|F_h|=3M/4$ at every column.

Set $S_h=F_h\cup F_{\sigma h}$. Read $r-h$ in coordinate order $i(h),i(h)+1,i(h)-1$ on the first three positions. All remaining differences must be nonzero. The possible prefixes form the following table, colored as shown.

| Color 0 | Color 1 |
|---|---|
| 111 | 211 |
| 221 | 222 |
| 022 | 121 |
| 212 | 021 |

Indeed $F_h$ has the four prefixes $2bc$ with $b,c\in\{1,2\}$ and also $111,121$. The other two come from $F_{\sigma h}$. Thus $|S_h|=M$. When $r\in F_h$ and its prefix at $h$ is $abc$, the prefix of this same row at $\sigma^{-1}h$ is $(c+1,a,b)$ modulo three. On the six possible transitions the two paths are
$$
111\ \to\ 211\ \to\ 221\ \to\ 222\ \to\ 022,
\qquad
121\ \to\ 212\ \to\ 021.
$$
The colors alternate. Both classes have $M/2$ members after including the tails. Let $\chi$ distinguish the first letter of an element of $D$ and choose $f_h$ to be any bijection matching the table colors with $\chi$. This proves (1).

Consequently at exactly three quarters of the targets the maximum over all such target sets meeting every column is $2N$, by [the three-column upper bound](puncture.md). At every larger density the maximum is $N$. The lower bound there works for every subset by simply keeping fewer outputs in the full-target construction.

## 3 · Three colors approaching density two thirds

For $n\ge2$ group the columns into triples with the same tail (all but their first coordinate). Use $\pi_j(h)=h+je_0$ for $j=0,1,2$. In each triple there are $3\cdot 2^{n-1}$ rows with all tail entries different from the fixed tail. Let $S$ contain any $3\lfloor M/3\rfloor$ of them, in groups of three with a common row tail and varying first letter. Use $S_h=S$ for all columns in the triple. Retain the two allowed pairs per selected row. Every column occurs. The density is
$$
\delta=\frac{2\lfloor M/3\rfloor}{M}\ \longrightarrow\ \frac23 .
$$

Partition $D$ into three classes of sizes at least $\lfloor M/3\rfloor$. For each $h$ choose $f_h$ injectively with $\chi(f_h(r))=r_0+h_0$ modulo three. Exactly $\lfloor M/3\rfloor$ assignments of each color are needed. For fixed $(r,s)$ the three values of $h_0$ in (1) give three different colors, as required. This gives $3N$ states.

The density is asymptotic in §3. We have no classification of all equality cases. [The finite tests](../../diagnostics/boundary88.py) reconstruct the functions and check both reports, the state permutation, and the column counts.
