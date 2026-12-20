# Version 41 · Looking backward and forecasting in expanding dynamics

Research draft for independent review. This follows [v40](https://github.com/WillyNilsson/AstrasMathematicalUniversality/pull/24). Sections 1–3 use consecutive observations with bounded error and no arbitrary faults except where specified. Section 4 retains the previous motion benchmark's fault model. These illustrative dynamical systems and the principles of expansion, observability and experimental design have a substantial classical literature. No priority claim or formal certification.

## 1. EXPAND-041 · Exact backward and forward error

Positions on the unit circle are in turns, with distance the shorter arc. Consider $x_{t+1}=m x_t\pmod1$, integer $m\ge2$. This is an expanding chaotic map. For example, each open arc eventually maps onto the whole circle and periodic points $j/(m^n-1)$ are dense. Its Lyapunov exponent is $\log m$. Observe positions from time 0 through T, each within $\epsilon$ of truth. No probability distribution is assumed. The risk is worst-case circular error minimized over all estimators, separately for each requested time. Assume
$$0<\epsilon<1/[2(m+1)].$$

**Claim.** At time $t\le T$ in the record the exact radius is $\epsilon m^{-(T-t)}$. At time $T+h$ for $h\ge0$ it is $\min(1/2,\epsilon m^h)$.

Indeed any two compatible trajectories have signed differences $d_t$ of magnitude at most $2\epsilon$. The integer $md_t-d_{t+1}$ has magnitude below one and vanishes. At time t all feasible states lie in the same measurement arc of length $2\epsilon<1/2$, so their diameter in that arc is at most $2\epsilon m^{-(T-t)}$. Use its midpoint. For future times propagate the last reading and use the circle diameter as a cap. To see sharpness take all readings zero. Every start in $[-\epsilon/m^T,\epsilon/m^T]$ fits. Their images fill the corresponding arcs or the full circle. An arc of length at most one has covering radius half its length, even when longer than a semicircle.

At $\epsilon=1/256$ and $T=4$ the same observation budget gives

| Expansion | Starting radius | Current radius | Two steps ahead | Four steps ahead |
|---|---:|---:|---:|---:|
| 2 | 1/4096 | 1/256 | 1/64 | 1/16 |
| 4 | 1/65536 | 1/256 | 1/16 | 1/2 |

The fourfold map gives a sixteenfold tighter starting estimate and a fourfold worse two-step guarantee. At four steps the full circle is possible for some records. For an equal elapsed time comparison, one step has the same assigned duration in the two models. These results concern deterministic worst-case error, not typical forecasting skill.

**Two failure modes.** At the excluded threshold the starts $\pm1/[2(m+1)]$ have differences alternating modulo one between $\pm1/(m+1)$ forever. Midpoint readings fit both. The strict condition is therefore sharp for uniform exponential shrinkage. Even with arbitrarily accurate later readings, losing the first reading makes 0 and $1/m$ indistinguishable as starts. Observing only every g steps replaces m by $m^g$, changing the safe noise threshold. Faster expansion can make sampling requirements more demanding.

## 2. COUPLING-041 · A nonlinear recurrence with memory

Let m be even and at least four. On the two-torus use
$$x_{t+1}=m x_t+x_{t-1}+\sin(2\pi x_t)/(4\pi)\pmod1.$$
The state is $(x_t,x_{t-1})$. The previous coordinate feeds into the next and can be recovered from two consecutive exact coordinates. This smooth invertible example has genuine curvature. At fixed points $(0,0)$ and $(1/2,1/2)$ the derivative traces are $m+1/2$ and $m-1/2$. Consequently no differentiable conjugacy with differentiable inverse to a constant-derivative affine map exists. This argument makes no claim about topological conjugacy.

Write $a=m-1/2$, $B=m+1/2+1/a$. In the tangent recurrence, forward vectors with $|v_t|\ge |v_{t-1}|$ enter that cone strictly and expand in maximum norm by at least $a-1$. The inverse recurrence does the same on the opposite cone. This is the usual uniform hyperbolic cone criterion. The estimates below use actual secants, without needing a statistical chaos assumption.

**Known previous position.** Fix $x_{-1}=0$ and take $2\epsilon(m+5/2)<1$. For any two compatible trajectories take signed differences through time T. The integer ambiguity disappears since the absolute sum of the coefficients bounding the difference equation is at most $m+1/2+1+1$. Thus
$$d_{t+1}=c_t d_t+d_{t-1},\qquad a\le c_t\le m+1/2,\qquad d_{-1}=0.$$
Here periodicity and the mean value theorem give the bound for any chosen local lifts. Nonzero differences retain sign and successive absolute ratios lie in $[a,B]$ by induction. The initial minimax radius lies between $\epsilon B^{-T}$ and $\epsilon a^{-T}$. The upper bound follows by the same arc argument as §1. For the lower bound use zero readings and the odd real lift of the recurrence. Every initial value up to $\epsilon B^{-T}$ in absolute value fits, by comparison to the zero trajectory.

The forecast radius h steps beyond T is at least $\min(1/2,\epsilon a^h)$. In the real lift the output at $T+h$ is a continuous strictly increasing unbounded function of the start, by the same secant recurrence. For every endpoint in the symmetric interval of that radius choose its preimage. Growth by at least a per step ensures all positions through T are within $\epsilon$ of zero. For an upper bound use $\min(1/2,\epsilon B^h)$ for $T\ge1$. Lift the last two feasible coordinates into their two measurement arcs and propagate without reducing until the end. Each pair of histories has same-sign differences in those two arcs with the previous magnitude at most $1/a$ times the last. Their lifted future difference is bounded by $2\epsilon B^h$, so use the midpoint of the lifted range and reduce. When T=0 use the known preceding coordinate. These are bounds, unlike the exact radii in §1.

**Unknown previous position.** Now allow $x_{-1}$ to vary. The worst-case starting radius stays exactly $\epsilon$ for every T. For $T\ge1$ fix a real $x_0=\epsilon$ and choose $x_{-1}$ so that $x_T=0$ in the real lift. Such a choice exists because $x_T$ is strictly increasing and unbounded in both directions as a function of $x_{-1}$ (first difference at time one equals the change of that parameter). Working backward from zero, the relation $x_{j-1}=x_{j+1}-c_j x_j$ relative to the zero trajectory gives alternating signs and backward magnification at least a. Thus every observed magnitude is at most $\epsilon$. Negate this trajectory for the other endpoint. The zero record accommodates both, while the first reading itself gives the upper bound. By compactness, the nested nonempty closed sets of preceding circle positions consistent with each finite zero record for fixed $x_0=\epsilon$ have a common point, so even an infinite future need not resolve the ambiguity. This is a stable-direction obstruction. It does not contradict exact recovery from two noiseless readings.

## 3. RATE-041 · Information needed and information gained

For the circle system, after T transitions the factor $m^T$ of improvement in initial radius equals $T\log_2 m$ bits of **resolution**. For a forecast tolerance $0<\rho<1/2$, the unsaturated guarantee requires last-reading accuracy $\epsilon\le\rho m^{-h}$ in the model of §1. Keeping tolerance fixed costs $h\log_2 m$ extra bits of precision relative to tolerance $\rho$. This is a metric calculation, not Shannon mutual information.

There is also a finite-message converse. To cover all possible starting positions by radius $\eta<1/2$ estimates needs at least $\lceil1/(2\eta)\rceil$ messages by arc length. With the sensor-error model, a deterministic encoder must therefore have at least $\lceil m^T/(2\epsilon)\rceil$ possible transcripts to retain the uncompressed initial guarantee, since noiseless data are among its inputs. This is only a necessary condition under noise.

For an exact observation example, take a uniform start with its canonical base-m digits, ignoring the null set of ambiguous expansions. At each time read the first L digits. The $T+1$ readings reveal exactly the first $L+T$ independent uniform digits. Their joint Shannon entropy is $(L+T)\log_2 m$, while separate storage without compression uses $(T+1)L$ base-m symbols. The next h shifts introduce $\min(h,L)$ fresh digits in the future length-L reading. Its conditional entropy given the record is $\min(h,L)\log_2 m$. Thus overlapping observations reveal the past and still leave a precisely countable future uncertainty. This digit model uses a known uniform prior and exact quantization. It is separate from arbitrary bounded errors.

## 4. ACCEL-041 · Independent acceleration benchmark

The state law is $p(t)=x+vt+At^2/2$ with unrestricted real parameters. Recover acceleration A using six distinct integer times from 0 through 15. Up to one reading may be arbitrary and every other reading is within $\epsilon=1/8$ of the true position. Compare uniform timing, the velocity design of [v40](https://github.com/WillyNilsson/AstrasMathematicalUniversality/pull/24), and two classical optimal-design objectives on exactly the same grid. The independent computation optimizes the two-state constraints by rational vertex enumeration.

### Closed expression for a fixed schedule

For h sample times, b arbitrary errors and s erasures, let $r=h-2b-s\ge3$. For every retained r-subset S let l and w be its endpoints and put
$$W(S)=\max_{u\in S}(u-l)(w-u).$$
The exact minimax absolute acceleration error is
$$R_A=4\epsilon/\min_{|S|=r} W(S).$$

By the common-record argument of v40 two possible trajectories must be within $2\epsilon$ at r common good times, and this condition suffices by splitting the other positions between faults and erasures. Their half-difference is a quadratic Q bounded by $\epsilon$ on S. Subtract the chord through its endpoint values. At u the deviation is $-Q''(u-l)(w-u)/2$ and has magnitude at most $2\epsilon$. Equality is achieved by
$$Q(t)=\epsilon-2\epsilon(t-l)(w-t)/W(S).$$
Opposite trajectories $\pm Q$ on a minimizing S certify necessity, and the midpoint of the extreme feasible accelerations gives the upper bound. With fewer than three common samples the unrestricted quadratic ambiguity is unbounded. The middle sample's placement matters as well as total span.

### Comparison

| Objective used to choose times | Times | Worst acceleration error |
|---|---|---:|
| Even spacing | 0, 3, 6, 9, 12, 15 | 1/36 |
| Constant-velocity optimum | 0, 1, 2, 13, 14, 15 | 1/24 |
| D-optimal | 0, 1, 7, 8, 14, 15 | 1/14 |
| Minimum least-squares acceleration variance | 0, 6, 7, 8, 9, 15 | 1/4 |
| Minimum worst-case acceleration error | 0, 1, 5, 10, 13, 15 or its reflection 0, 2, 5, 10, 14, 15 | 1/50 |

Both minimizing schedules give minimum W of 25, compared with 18 for uniform timing. The reduction from $1/36$ to $1/50$ is 28%. This is a finite design optimum, with no claim of a general optimal time formula or improved published bound.

For the comparison designs write X for rows $(1,t,t^2)$. D-optimality maximizes $\det(X^TX)$, the sum of squared Vandermonde triple determinants by Cauchy–Binet. The acceleration variance for independent unit-variance errors is $4\sum_{i<j}(t_i-t_j)^2/\det(X^TX)$ by the cofactor formula. The variance-optimal design has variance $3/3028$ versus $592/381333$ for the robust optimum. The variance-optimal schedule performs better on its own objective. The table evaluates every schedule with the best bounded-error estimator, not least squares on corrupted data.

**Independent check.** For each schedule and each set of four shared good times, solve all triples of active signed constraints $Q(t)=\pm1/8$ by exact elimination and retain feasible vertices. Any three rows at distinct times are independent, so each polytope is bounded. Maximize the absolute acceleration coordinate at its vertices. The vertex search finishes before importing the product formula for comparison. All 8,008 radii agree. It shares the half-difference model. The two computations each consider all 8,008 schedules. Reusing the 1,820 possible four-time subsets saves work.

Run `python3 diagnostics/check_chaos41.py` and `python3 diagnostics/crosscheck41.py`. The digit check enumerates finite prefixes for 108 configurations. Circle arithmetic, timing objectives and vertex search are exact. The coupled tests use floating point, finite horizons and tolerances explicit in the script. These trajectories illustrate the proof and do not certify its generality. Priorities for review are the wrap threshold, the unknown-predecessor counterexample, entropy versus resolution and the acceleration criterion.
