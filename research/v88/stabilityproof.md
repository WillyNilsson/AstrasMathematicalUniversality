# V88 · Proof of the one-prime bound

[Statement](stability.md) · [With arithmetic estimates](stabilitybudget.md) · [Checks](stabilitychecks.md)

## 1 · The weights

For real $x,y$ put
$$
 L_w(x,y)=w\log(\exp(x/w)+\exp(y/w))
$$
when $w>0$ and use $\max(x,y)$ at zero width. At each direct sum the first child has weight $\alpha$ given in [§1](stability.md), evaluated at the **reference** prices $x,y$. The second has weight $1-\alpha$. Convexity, or the tangent to $\log(1+\exp t)$, gives
$$
 L_w(x,y)-L_w(a,b)\le\alpha(x-a)+(1-\alpha)(y-b). \tag{40}
$$
This remains true for the indicated choice of a maximizing child at width zero.

Write $\Phi(f)$ for the value of the expression when given prices $f_i$ at the leaves, using ordinary addition at products and $L_w$ at direct sums. Write $C_f(d)$ for the output of the same tree with leaf charges $d_i$, adding at products and taking the above weighted mean at direct sums. The weights use the child values for $f$. By induction
$$
 \Phi(f)-\Phi(p)\le C_f(f-p),\qquad C_f(d)=\sum_i a_i d_i,\qquad
 a_i\ge0,\quad\sum_i a_i=C_f(\mathbf 1).
$$
All occurrences of the same leaf may be collected. The last total is the size $l$.

## 2 · Two uses of the sum bound

Use $f_i=J(X_i;y_i)$ and $p_i(r)=P(X_i;ry_i)/r$. For $s=J(X)$ we have $s=\Phi(f)$ and $p=P(X;ry)/r=\Phi(p(r))$ at the root. This uses the exact local direct-sum law, including the scaling of widths under dilation. Take a nonzero $Y$ with $N(X-Y)\le e^{-b}$ and $b>0$. Thus $N(Y)=1$. Set $u=J(Y)$. Apply the local sum bound to $X=Y+(X-Y)$, then the ordinary one to $X-Y$. By [the large-distance bound](localorbit.md),
$$
 p\le L_w\big(u,L_w(s,u)-b/r\big) . \tag{41}
$$
A zero difference causes no difficulty. The same bound holds with $N(X),N(Y)\le1$ if $Y\ne0$. At positive width one can also use the inequality in exponential coordinates when $Y=0$.

For $s-p\le d$ with $d\ge0$, using $L_w(x,y)\le\max(x,y)+w\log 2$ twice gives
$$
 s\le u+d+w\log 2
 \quad\text{or}\quad b/r\le d+2w\log 2 . \tag{42}
$$
Indeed when $s>u$, either the first argument of the outer maximum wins or the second is at most $s+w\log 2-b/r$. This estimate is independent of the dimension of the array.

## 3 · Uniformity

Fix $\epsilon>0$. Choose $r>0$ so that $f_i-p_i(r)\le\epsilon/2$ for the entire finite list. By (40), $d=n\epsilon/2$ works on all expressions of size at most $n$. Choose any $c>r\epsilon/2$. For $b=cn$ and large $n$ the second option in (42) is impossible, while $W\log 2\le n\epsilon/2$. This proves (39).

The same proof allows a fixed finite collection of arrays with placements varying in a compact set if the tree identities are respected. Indeed the divided prices $P(X;ry)/r$ and the limits are uniformly Lipschitz in $y$, with constant controlled by the logarithms of the respective leg dimensions. This follows by moving the legs one at a time with wires in both directions. A finite net suffices.

If a fixed list has a bound $r(f_i-p_i(r))\le d_i$ for all $r>0$, any $c>A$ works for all $\epsilon>0$ on expressions with $C_f(d)\le An$. Choose $r$ with $A/r<\epsilon$, and use $d=An/r$ in (42). This explains why a finite bound on the unscaled loss is stronger than convergence after division. The [product argument](stabilitybudget.md) shows that the comparison prices need not be the same for every test.
