# V88 · Which arithmetic losses can actually coexist?

**Status.** Hand theorem for review, with [separate formal and numerical checks](contactchecks.md). The upper bound is the fixed-field abc estimate in a marked-line form. The construction below exhibits points attaining every profile allowed by that upper bound. These are statements about sequences of points over one fixed number field.

## 1 · An example before the definitions

For a large primitive sum $a+b=c$ attach a number to each term, for instance $1-\log\operatorname{rad}(a)/\log c$ to $a$. A number near one means the distinct prime factors of that term account for very little of the full size $\log c$. This can happen because the term is small, because the same primes recur to high powers, or both.

The three limiting numbers lie between zero and one and sum to at most two, assuming rational abc. The converse in this note gives **every** such triple of limits. More is possible. One can specify how much of each deficit remains at any particular prime or at the real place. The rest can occur at primes tending to infinity. The restrictions on these specifications matter, as a place cannot approach two different marked points at positive speed.

[The three-point upper bound](lean/V88/ContactTriangle.lean) is equivalent to the [OpenAI abc statement](lean/V88/SharedAbc.lean). The earlier [four-by-four test](fourtest.md) measures six points at once. Here we permit every closed point of the projective line simultaneously.

## 2 · The coordinates

Fix a number field $K$ of degree $d$ and let $P=(x:y)\in\mathbb P^1(K)$ have absolute logarithmic height $h$. Use the usual absolute values extending the rational ones, the complex modulus at complex places, and weights $n_v=[K_v:\mathbb Q_v]/d$, with the underlying rational place understood. Use the maximum of the two absolute values for $\|P\|_v$ on a representative. Thus $h=\sum_v n_v\log\|P\|_v$.

A closed point $i$ means an irreducible homogeneous binary form $F_i$ over $K$ up to scalar, of degree $d_i\ge1$. Include the point at infinity. A root always means a projective root. Use the maximum coefficient norm for $\|F_i\|_v$ and its corresponding logarithmic height $h(F_i)$. For $F_i(P)\ne0$ define
$$
 e_{i,v}(P)=n_v\log\frac{\|F_i\|_v\|P\|_v^{d_i}}{|F_i(P)|_v}.
$$
At a finite $v$ this is a nonnegative integer $k_{i,v}$ times $b_v=(\log N\mathfrak p_v)/d$. In primitive local coordinates $k_{i,v}$ is the order of the evaluation of a locally primitive form. At infinity $e_{i,v}\ge-n_v\log(d_i+1)$. The product formula gives the exact identity
$$
 \sum_v e_{i,v}=d_i h+h(F_i).
$$
Define the truncated count and the normalized deficit
$$
 T_i(P)=\sum_{v\ {\rm finite},\ k_{i,v}>0} b_v,\qquad
 \Delta_i(P)=d_i-\frac{T_i(P)}{h}.
$$
Only positive heights are used. For each fixed $i$ the evaluation is nonzero eventually along any sequence with $h\to\infty$. No simultaneous avoidance of all $K$-rational points is intended.

## 3 · The complete list

A profile specifies all the following limits along the **same sequence** with $h\to\infty$.

* For each closed point $i$, $\Delta_i(P)\to\delta_i$.
* For every place $v$, $P\to z_v\in\mathbb P^1(K_v)$.
* For every $i,v$, $e_{i,v}(P)/h\to\alpha_{i,v}$.

**Theorem under fixed-field abc.** Such a sequence exists if and only if
$$
 \begin{gathered}
  0\le\delta_i\le d_i,\qquad \sum_i\delta_i\le 2,\\
  \alpha_{i,v}\ge0,\qquad \sum_v\alpha_{i,v}\le\delta_i,\qquad
  \alpha_{i,v}>0\ \Longrightarrow\ F_i(z_v)=0 .
 \end{gathered}
 \tag{1}
$$
Sums of nonnegative terms mean suprema of finite sums. There are no further conditions on the specified limits $z_v$. In particular $\alpha_{i,v}=0$ is allowed when $F_i(z_v)=0$. Approach may be much slower than exponential in the height. At any one place at most one irreducible form can vanish at the limiting position.

The unassigned part $\delta_i-\sum_v\alpha_{i,v}$ has a precise interpretation. By the product formula
$$
 h\Delta_i+h(F_i)
   =\sum_{v\mid\infty} e_{i,v}
     +\sum_{v\ {\rm finite}}(k_{i,v}-1)_+ b_v.
 \tag{2}
$$
Subtract any fixed finite list of local contributions and pass to the limit divided by $h$. Exhausting the places leaves exactly the part coming from repetitions outside every fixed finite list. It can be positive even if every fixed finite place has limiting contribution zero.

## 4 · What input is used?

[The upper estimate](contactupper.md) follows either from OpenAI's moving binary forms bound restricted to fixed data or from the ordinary fixed-field abc statement in the AAC convention via an elementary marked-line reduction. It is also necessary already for three linear forms.

[The lattice argument](contactlattice.md) needs neither abc nor a moving-divisor statement. It arranges prescribed local contacts with bounded error on an unbounded sequence of heights. [Completion](contactfull.md) uses the upper estimate only at the end, to show that no additional unprescribed losses remain. Thus the exact profile theorem for all lists at fixed $K$ is itself equivalent to fixed-field abc. There is no independent proof of the upper estimate here.

The result suggests comparing the two source approaches by the set of simultaneous local and global measurements they support. It concerns a concrete family of measurements. It does not identify their chosen tensor prices or all possible arithmetic laws.
