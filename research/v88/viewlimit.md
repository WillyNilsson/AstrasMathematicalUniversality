# V88 · The obstruction for any two quadratic maps

[Statement](threeviews.md) · [Stable inverse](viewinverse.md) · [Dependence on the field](viewfield.md)

## 1 · Alternating pairs

Let $f,g$ be any two degree-two rational functions over a number field $K$. Each has a nonidentity fractional linear involution over $K$ preserving its fibers. Indeed $K(t)/K(f)$ is a separable quadratic field extension. Its nontrivial automorphism fixes $K$ and is a fractional linear change of variable because it has a rational inverse. Equivalently after removing the diagonal factor in $f(x)=f(y)$ one has an equation of bidegree $(1,1)$ for the other root. The involution exchanges the two members of each unramified fiber and fixes a ramification point.

Denote the involutions by $p,q$, and put $a=qp$. For a positive integer $n$ choose a starting point $z\in\mathbb P^1(K)$ and form
$$
 x_j=a^j z,\qquad y_j=p x_j .
$$
We can arrange that $x_i\ne y_j$ for $0\le i,j<n$. Indeed $a^i\ne p a^j$ as maps. Otherwise $p$ and hence $q$ belong to the same cyclic group $\langle a\rangle$. It has at most one element of order two, which would force $p=q$, then $a=1$, a contradiction. Each pair of distinct maps agrees in at most two points. Avoid finitely many such points in an infinite line. [PathExist](lean/V88/PathExist.lean) checks this abstract group argument.

Give the first list weights $1/n$ and the second list weights $1/n$, summing any repetitions **within** a list. This defines two nonnegative measures $\mu,\nu$, each of mass one, supported on $K$-rational points, with $\|\mu-\nu\|_1=2$. They satisfy the individual and total conditions of [the profile theorem](contacts.md) with arbitrary identical local positions and zero speeds. Under fixed-field abc they come from two actual sequences. These sequences can depend on $n$.

## 2 · Two views miss almost the same difference

The first images coincide since $f(x_j)=f(y_j)$. Under $g$ we have $g(y_j)=g(x_{j+1})$ and only the endpoints remain.
$$
 \mu_g-\nu_g=\frac1{2n}\big([g(x_0)]-[g(x_n)]\big),
$$
where brackets stand for point masses. The known ramification terms cancel. Thus the second output distance is at most $1/n$. This holds for arbitrarily large $n$. If $a$ has finite order take a multiple of that order and the second distance also vanishes. The two output sets of limiting positions and speeds agree exactly, even when the global deficit lists differ by the two endpoints.

With $k$ maps ordered by nonincreasing weights choose the first two for this construction. Every additional map has output distance at most one by the triangle inequality. Hence the ratio in (13) is at most
$$
 \frac12\left(\frac{w_2}{n}+\sum_{i=3}^k w_i\right).
$$
Letting $n$ tend to infinity proves optimality even if one is free to design all the quadratic maps. In particular no pair has a positive uniform lower bound. No assumption of exact coincidence or a bound on the height of the chosen starting points is needed.

## 3 · If some whole lists may be wrong

Suppose up to $t$ of the $k$ output **lists** may be arbitrary and the others have aggregate $\ell^1$ error at most $\epsilon$. Use the separated maps with unit weights. If $k\ge2t+3$, any two candidate inputs fitting the report agree with it to this tolerance on their respective sets of good indices. Those sets have at least $k-2t$ common members. The sum of the distances of their true outputs there is at most $2\epsilon$ by the triangle inequality. Applying (13) to the common subfamily gives input distance at most
$$
 \frac{4\epsilon}{k-2t-2}.
$$
This bounds the diameter of all compatible inputs, with exact uniqueness when $\epsilon=0$.

The minimum number for such a **uniform stability guarantee** is sharp. For $k\le2t+2$, leave at most two lists in common and split the rest between two groups each of size at most $t$. On the two groups report respectively the first and second candidate's outputs. On the common indices report the first candidate's outputs. If there are two common maps, the construction above gives two candidates of distance two with discrepancies arbitrarily small there. With one common map the two distributions may be supported on the two rational members of a single unramified fiber, giving identical outputs. With none there is no comparison. Thus a uniform stability modulus tending to zero is impossible over the class of profiles under consideration. This argument leaves room for **exact** uniqueness in some cases with just two good views.
