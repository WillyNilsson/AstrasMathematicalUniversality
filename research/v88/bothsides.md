# V88 · When the test symbol is itself copied

[Statement](twoletters.md) · [Diminishing returns](attachments.md) · [Angular limit](anglesplit.md) · [Inversion](recoverprofile.md)

## 1 · The innermost copy in a sector

By [anglesplit (7)](anglesplit.md) and [the uniqueness lemma](recoverprofile.md), $R(X,\{y\})$ is given by the formula in [twoletters](twoletters.md). The same holds for $R(\{x\},Y)$ by exchanging the two groups and transposing the pairing, since the nonzero invariant factors of the transpose agree. The change $u\mapsto -u$ converts the orientation. No symmetry of the price is needed.

In particular, if $y$ lies on the segment from $b$ to $y'$ and $y\in U$, then
$$
 R(\{b\},U\cup\{y'\})=R(\{b\},U).
\tag{1}
$$
Whenever the gap from $b$ to the nearest point of $U$ is positive, $y$ is beyond $b$ and the farther point $y'$ cannot lower the gap. In any other direction the gap is already zero. By [attachments §2](attachments.md), the loss $R(A,U)-R(A,U\cup\{y'\})$ can only decrease when $A$ grows. Thus (1) holds with any $A$ whose convex hull contains $b$ as the first argument.

Fix a polygon vertex $p$ and a point $y\in Y$ minimizing $u\cdot y$ on all of $\Gamma_p$. We claim
$$
 I_p(X,Y)=I_p(X,\{y\}).
\tag{2}
$$
First suppose $u\cdot(y'-y)>0$ throughout the closed arc for every other $y'\in Y$. For fixed $x\in X$ and for large $L$, the point $b=y-L(y'-y)$ has $b-x$ strictly inside the tangent cone to $P$ at $p$. Indeed its dot product with every normal in the arc is strictly negative. Thus $b$ lies in $x+t\operatorname{conv}(P-p)$ for all sufficiently large $t$. This uses the finite polygon inequalities, with strict negative directions at the active sides and slack at the other sides. Apply (1) with $A=X+K_{p,t}$.

Start with $U=\{y\}$ and add the other points one at a time. At each step the old $U$ still contains $y$, so (1) applies to that **whole old set**, with $b$ chosen separately for this new point. Only finitely many bounds on $t$ are needed. This proves (2) in the strict case. The fact that the seed is shared makes this step important. Knowing equality for separate pairs alone would not have justified the joint conclusion.

For ties, keep $y$ fixed and move every other point by $\epsilon u_p$, with $u_p$ the central normal. The projection of this displacement is strictly positive on the arc. Movement of the affected legs and continuity of $W$ bound the error uniformly in $t$, so (2) follows on letting $\epsilon\downarrow0$.

## 2 · Combining the two sides

For fixed $X,Y$, take even regular polygons with mesh tending to zero, using the same subsequence as in [anglesplit §4](anglesplit.md). Only a bounded number of normal cells contain any switch of a maximizing $x$ or minimizing $y$. Their total contribution tends to zero by [anglesplit (2)](anglesplit.md). On every other cell use [anglesplit (3)](anglesplit.md) and (2) above. Its contribution is $H_p(y-x)$ for the fixed maximizing and minimizing points on that cell. By [anglesplit (5)–(6)](anglesplit.md) and the uniqueness lemma the sum tends to
$$
 \int f\!\left(\min_{y\in Y}u\cdot y-h_X(u)\right)d\sigma(u)
$$
where $f$ vanishes for nonpositive arguments. This proves [twoletters (2)](twoletters.md).

## 3 · How much loss remains at very large distances?

Let the rank of the character table be $q$ and let $\bar\ell=q^{-1}\sum_{i=1}^q \ell_i$. For the perfect pairing $q=|G|=|H|$. At large $r$ the difference $r\log q-g(r)$ tends to $\bar\ell$ and $r(\log q-g'(r))$ tends to zero by expansion of the finite sum at $1/r=0$. Both differences are bounded on the positive ray. Thus [recoverprofile (3)](recoverprofile.md) gives
$$
 \lim_{s\to\infty}(s\log q-f(s))=\frac{2\bar\ell}{\pi}.
$$
The difference is between zero and that limit since $f$ is convex with slopes bounded by $\log q$. If $\alpha$ denotes the angular length in radians of the oriented separating directions $\{u:a_{XY}(u)>0\}$, dominated convergence gives
$$
 \boxed{\lim_{t\to\infty}\big(h(T_B;tX,tY)-P(T_B;tX,tY)\big)
             =\frac{\alpha}{\pi}\bar\ell.}
$$
Here $h$ is the common ordinary price and both sets are dilated. For the perfect pairing the inverse character matrix is the conjugate transpose divided by $q$, and the conjugate rows are a permutation of the rows. Hence $2\bar\ell=-\lambda\log |q|_v$ by determinants. The same computation on the nondegenerate quotient handles kernels. This limit is the local derivative contribution used in [completion](completion.md), after division by the rate. It depends only on the angle and the order, even though the full curve can distinguish groups of the same order.
