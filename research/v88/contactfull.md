# V88 · Completing the prescribed limits

[Statement and notation](contacts.md) · [Local construction](contactlattice.md) · [Upper estimate](contactupper.md)

For a finite list, fill the unused part of the bound two with two new distinct linear forms, splitting it equally. At finitely many observed places use the prescribed positive contacts as weights. For every mark, including the two new ones, give its remaining deficit to one fresh prime with a simple local root, using distinct primes outside the observed set. Skip zero weights. Each rational line has weight at most one by the degree cap.

There are infinitely many usable primes. For a finite root, clear denominators and choose $x_0$ with $b=f(x_0)\ne0$ for the integral affine equation. The polynomial $f(x_0+bT)/b$ has coefficients in $\mathcal O_K$ by expansion at $x_0$ and is integral with constant term one. Take integer $T$ divisible by the rational primes below a finite forbidden list including bad coefficients, divisors of $b$ and discriminant primes. The absolute norm tends to infinity as $T$ increases through these multiples, yielding a new divisor and a simple root. Lift by Hensel. Infinity has a linear equation.

At observed places without positive weight choose open directions close to the desired limits but away from the finite set of roots, with closures avoiding those roots. At active places all other marked forms stay away from zero in the limit. The lattice construction and (2) give each deficit at least its desired value up to $o(1)$ as height increases for this fixed list. By (3) the sum is at most $2+o(1)$ in the limsup sense. Since the desired values sum to two, every individual deficit converges to the desired value.

Exhaust the countable marks and places by finite lists, including all infinite places from the start. Use smaller neighborhoods and larger heights at each stage, ensuring all errors on that finite stage are below $1/n$. At each step the new filler forms need only lie outside the current list. Choose height large enough also that every newly assigned prime has $b_v/h<1/n$. This yields one sequence realizing every coordinate. A fresh prime varies with the stage even when all prescribed contacts at fixed places vanish. These arguments use no uniformity across the successive finite lists.

## What is attained before using abc?

For any assignment (1), the same construction **without** (3) gives all prescribed positions and local speeds and
$$
 \liminf \Delta_i\ge\delta_i
$$
for every $i$. To see this, choose each finite stage so that (2) alone gives all the required lower bounds to within $1/n$. At observed places whose desired contact involves a mark outside the current list, either enlarge the list to include it or defer that contact to a later stage. For each fixed pair it is eventually included. At a zero-speed place choose the neighborhood first and then take height large enough to dominate its finite bounds on the contact functions. Weighted places converge to their targets because their contact coordinates are given by the specified local ratios. Thus saturation uses the arithmetic upper estimate exactly once, in excluding additional loss. The local construction by itself cannot certify its absence.

For the three numbers of the [opening example](contacts.md), take $P=(a:c)$, so the marks $0,1,\infty$ read $a,c-a,c$ in primitive coordinates. Set all prescribed speeds to zero and choose the real limit strictly between zero and one. For each allowed triple the construction yields positive coprime summands, with $h=\log c$. This choice of interior real limit would be incompatible with a positive real speed at any of the three marks.
