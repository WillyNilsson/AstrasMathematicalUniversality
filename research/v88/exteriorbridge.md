# V88 · Reading a finite-place interaction from ordinary exterior powers

[Local character tables](twoletters.md) · [A finite comparison in Lean](lean/V88/Intersections.lean) · [Controls](profilechecks.md)

**What is being compared?** Choose any calibrated finite-place price as in [twoletters §1](twoletters.md) at a place over $2$. This includes the price obtained from [an AAC functional](price.md) when its layout rates on the plane equal half perimeter. Independently choose **any ordinary whole Euclidean spectral plane**, even over another field. The latter is the input in [OpenAI, *Arithmetic tensor geometry*, Appendix B, Theorem B.1 and (B.2)][atg]. Neither price has to be chosen optimally or averaged. Below we only compare the specified inputs. The result uses the hand proof in [twoletters](twoletters.md).

## 1 · The exterior calculation

For two lists of positions $X,J$, with $X$ nonempty, use the same nonzero rank-one column $1$ at every position. Give score zero to $X$ and score $-a$ to $J$. Put $a=\lambda\log 2$. With $n$ colors, at each column choose a subset of the colors. Retain the coefficient given by the determinant of their color basis vectors in column order. It vanishes unless the subsets partition the colors. In particular signs are retained.

A sector fixes the sizes of those subsets. Write $M_n(X,J;a)$ for the maximum over nonzero sectors of their ordinary **natural-log** price minus $a$ times the number of colors assigned to $J$. ATG gives
$$
 F(X,J;a)=\lim_n M_n(X,J;a)/n=
 \mathbb E\max\left(\max_{x\in X} Z\cdot x,\max_{y\in J}(Z\cdot y-a)\right),
$$
with the second maximum omitted for $J=\varnothing$. The common random vector $Z$ is the one in [twoletters (3)](twoletters.md). ATG's one-sided error for a sublist of $(X,Y)$ is at most
$$
 0\le F(X,J;a)-M_n(X,J;a)/n\le
 \epsilon_n=(|X|+|Y|)\,W(X\cup Y)\,\log(n+1)/n.
$$

## 2 · The transfer

For a nonempty second list $Y$ put
$$
 D_n=\sum_{J\subseteq Y}(-1)^{|J|+1} M_n(X,J;a)/n .
$$
Here and below subsets are taken on the indices, so the empty term has sign minus. With $B(x,y)=(-1)^{xy}$ on two bits the unnormalized finite-place price satisfies
$$
 \boxed{\quad\left|P(T_B(X,Y))-
 \big((W(X)+W(Y))\log 2+D_n\big)\right|
 \le 2^{|Y|-1}\epsilon_n .\quad}
\tag{1}
$$
Either list can be taken as the second one. In particular use the smaller to reduce the error bound. This controls the sector limit. It does not assert an efficient algorithm for computing the sector prices.

Indeed, for fixed $Z$ write $t=\max_X Z\cdot x$ and $z_y=Z\cdot y-a$. Then
$$
 \sum_{J\subseteq Y}(-1)^{|J|+1}\max(t,\max_{y\in J}z_y)
    =(\min_{y\in Y}z_y-t)_+ .
$$
For one point this is subtraction. Adjoining $b$ replaces a function of $t$ by its value there minus its value at $\max(t,z_b)$. This proves the identity by induction. Taking expectation and using [twoletters (3)](twoletters.md) gives the limit. The equal numbers of positive and negative signs and the one-sided error give (1).

In the other direction, the exterior value $F(X,Y;a)$ minus $F(X,\varnothing;a)$ is the expectation of the **maximum** of the positive parts. This is the same alternating sum over nonempty $J\subseteq Y$ of the expected **minimum** on $J$. Hence the complete two-score rank-one calculation is recovered from the finite prices, using $F(X,\varnothing;a)=W(X)\log 2$ by isotropy and $\mathbb E(Z_1)_+=\log 2$. Positive rescaling of the positions and of the answer gives any desired positive score difference at this same fixed rate. Common scores are trivial shifts, and the zero difference is given by width.

**Boundary of the comparison.** A minimum here corresponds to one symbol copied to all the positions of $Y$. Confusing that with a maximum gives a different result even on the line. With $X=\{0\}$ and $Y=\{-1,1\}$, the minimum contributes zero, whereas the maximum contributes $2\log(1+e^{-a})$. This is an equality of numerical tests in the two theories. It does not identify a preferred witness or imply any arithmetic inequality for all tensors.

[atg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=97
