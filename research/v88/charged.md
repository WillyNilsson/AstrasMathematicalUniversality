# V88 · Exactly which linear reports can be supplied?

**Result.** [The earlier calculation](alphabet.md) gave agreement of all calibrated prices on linear reports up to a critical score. Here we allow **all nonnegative scores** and classify which further reports can be read by integral maps at one receiver. Two kinds of information suffice. Below the threshold keep a sequence of vector spaces. Above it keep a directed distance on the quotient. A [comparison with ordinary integer matrices](chargedminors.md) detects an obstruction to replacing the valuation by a degree count over its residue field.

[Proof](chargedproof.md) · [Global comparisons](chargedglobal.md) · [General carry theorem](chargedcarry.md) · [Strict discrepancy](chargedgap.md) · [Checks and limitations](chargedchecks.md)

## 1 · The experiment

Let $K$ be a number field containing a primitive $p$th root $\zeta$, $v$ a place above $p$, $\varpi$ a local uniformizer, $\pi=\zeta-1$. Write $c=\operatorname{ord}_v\pi$. Use **integer units** in this note. To get price units multiply by $h=-\lambda\log|\varpi|_v>0$. Thus $hc=\lambda\log p/(p-1)$. Units multiplying a coordinate do not change the local row lattice.

The input runs over $x\in X=\mathbb F_p^r$. One site has its full basis record. At a second site give a list of linear forms $g_i\in X^*$ and costs $w_i\in\mathbb N$, allowing repetitions and zeros. The column at $x$ is
$$
 \bigotimes_i(1,Y_i(x),\ldots,Y_i(x)^{p-1}),
 \qquad Y_i(x)=\varpi^{w_i}\frac{\zeta^{g_i(x)}-1}{\pi}.
$$
Write $M$ for the matrix of columns. A report $(g,t)$ is **supplied** if its column can be appended as a tensor factor by one linear map over the local integers at the second site. This must work for all $x$ and preserve the original column. Equivalently all the rows in the enlarged matrix belong to the old row lattice.

## 2 · The minimum cost

Combine two costs by
$$
 a\star b=\max(a,b,a+b-c).
$$
For each $g$ minimize the cost of a word in the given forms that sums to $g$, counting repetitions. The empty word has cost zero. Call the minimum $\tau(g)$ and set it to $\infty$ when there is no such word. The rule is associative. A list of costs at most $c$ costs their maximum. If any exceeds $c$, the word costs $c+\sum_i(w_i-c)_+$ with multiplicities. Deleting any $p$ copies of the same form never raises the cost.

**Theorem.** With this one function,
$$
 \boxed{ (g,t)\text{ is supplied }\quad\Longleftrightarrow\quad \tau(g)\le t. }
 \tag{1}
$$
This includes all integral linear output maps, even ones mixing every coordinate. Equivalently, on the span of the forms $\tau$ is the **greatest** nonnegative integer function with
$$
 \tau(0)=0,\qquad \tau(g_i)\le w_i,\qquad
 \tau(g+g')\le\tau(g)\star\tau(g').
$$
Concatenation proves the last inequality. Apply any candidate function to each word for the converse. Every finite function obeying the zero and sum rules occurs, by listing all the forms with those costs.

For $t\le c$ put $L_t=\operatorname{span}\{g_i:w_i\le t\}$. Then $\tau(g)\le t$ means $g\in L_t$. Above $c$ put $L=L_c$ and $E=\operatorname{span}\{g_i\}/L$. On $E$ define
$$
 D(\xi)=\min_{\sum_i k_i\bar g_i=\xi}
      \sum_i k_i (w_i-c)_+,\qquad 0\le k_i<p .
 \tag{2}
$$
For $g$ in the span, $(\tau(g)-c)_+=D(\bar g)$. Indeed a lift can be corrected by a word of cost at most $c$. The cost from $\xi$ to $\eta$ is $D(\eta-\xi)$. It need not equal the reverse cost. This is a reason for keeping track of which operation each generator implements.

## 3 · Why the distinction matters

For $p=3$, one nonzero form $g$ of score $c+2$ supplies $2g$ first at $c+4$. Interchanging $g$ and $2g$ leaves every original two-site price unchanged by permuting the input. The [joint test](chargedglobal.md) distinguishes them by asking to keep both outputs. A basis-independent rank function on this one-dimensional space has no orientation information.

At $p=2$, two independent forms of score $c+2$ also first supply their sum at $c+4$. At score $c$ they already supply their sum at $c$. This explains the [first failure of the rank calculation](alphabetchecks.md) above the ceiling.

The rule is about the finite-place input after fixing a valuation. Its relation to the two global approaches is testable. The exact same threshold can be read by [an equality of two total arithmetic margins](chargedglobal.md), where the archimedean observations cancel. No choice of a particular minimizing global geometry is needed for these measurements.
