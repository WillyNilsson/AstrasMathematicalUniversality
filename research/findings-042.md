# Version 42 · Two-sided observations, entropy and Lorenz reconstruction

Draft for independent review, after [v41](https://github.com/WillyNilsson/AstrasMathematicalUniversality/pull/25). The linearized volume results, bounded-noise example, stochastic time-reversal calculation and numerical experiment have different assumptions. No formal certification or priority claim. The standard ingredients are observability Gramians, Lyapunov regularity, change of variables, relative entropy and nonlinear least squares.

## 1. SPECTRUM-042 · Which directions do past and future observations resolve?

Fix an invertible tangent evolution $F_t$ from time zero to time t, with $F_0=I$. At integer times $-P$ through F observe the full tangent state with equal unit weight. Use F without subscript for the future horizon. The information matrix is
$$G_{P,F}=\sum_{t=-P}^F F_t^\top F_t.$$
The unit-energy uncertainty ellipsoid at zero has volume proportional to $1/\sqrt{\det G}$. Under independent isotropic Gaussian noise the linear least-squares covariance is $\sigma^2 G^{-1}$. These are linear statements. A nonlinear model needs a local approximation or a separate global argument.

**Finite-window identity.** Hold the measurements fixed and move the target to time j. The new design matrix is the old stack right-multiplied by $F_j^{-1}$. Thus $G_j=F_j^{-\top}G_0 F_j^{-1}$ and
$$\mathrm{Vol}_j/\mathrm{Vol}_0=|\det F_j|.$$
The same transport works for partial linearized sensors of fixed weights if the stack has full column rank. A small determinant can coexist with a long axis. Expected squared Euclidean error instead depends on the trace of the covariance.

**Asymptotic statement.** Assume a two-sided Lyapunov regular basis $v_i$ with $\log\|F_t v_i\|=\lambda_i t+o(|t|)$ as $t\to\pm\infty$ and subexponentially small angle losses. Precisely, the matrix of normalized image columns has inverse norm $\exp(o(|t|))$. Along windows with $N=P+F\to\infty$,
$$\tfrac12\log\det G_{P,F}= F\sum_{\lambda_i>0}\lambda_i + P\sum_{\lambda_i<0}|\lambda_i|+o(N).$$
Logs here are natural. To prove the upper bound apply Hadamard to the Gramian in the fixed basis. Each stacked column has log norm at most $\max(F\lambda_i,-P\lambda_i,0)+o(N)$ by taking the largest term and paying at most half the log of the sample count. The pointwise little-o estimates are uniform at scale N over this window by separating finitely many small times. For the lower bound select the endpoint block for each maximizing time and apply the corresponding row of the inverse normalized image matrix. The resulting d scalar functionals on the stack have combined norm $\exp(o(N))$ and give a diagonal matrix on the basis, with diagonal entries the chosen image norms. They cannot increase d-volume by more than $\exp(o(N))$. Changing back from the fixed basis costs a constant factor. Neutral exponents contribute zero at exponential scale, even though their errors may improve polynomially.

The identity is an asymptotic for full tangent information, not a way to infer the global nonlinear posterior or all its axes from the spectrum alone. In particular one must specify the observation norm, sensor and target.

## 2. TWOSIDED-042 · A case where both sides are necessary

Consider the torus automorphism induced by the symmetric integer matrix
$$A=\begin{pmatrix}2&1\\1&1\end{pmatrix},\qquad \lambda=(3+\sqrt5)/2.$$
It has orthogonal eigendirections of multipliers $\lambda$ and $1/\lambda$. At each time from $-P$ to F observe a point on the flat torus to Euclidean distance at most $\epsilon$, with $2(1+\lambda)\epsilon<1$. Use local coordinates centered at the time-zero reading, measuring each component of the displacement separately. This avoids assigning a global linear coordinate to a torus.

For two compatible histories the shortest difference vectors $d_t$ have norm at most $2\epsilon$. The integer vector $d_{t+1}-Ad_t$ has norm below one and vanishes. Hence the exact worst-case error radii for the unstable and stable coordinates at time zero are respectively
$$\epsilon\lambda^{-F},\qquad \epsilon\lambda^{-P}.$$
Indeed their feasible widths are at most twice these values by the corresponding endpoint constraint. Midpoints give the separate upper bounds. For zero readings opposite displacements at either stated radius along its single eigenvector stay within tolerance throughout, proving sharpness. The true displacement relative to the zero-time reading has a unique short lift and every pair in that ball differs by its shortest lift under this threshold.

With eight transitions and nine readings, all-future data leave stable-direction error $\epsilon$, and all-past data leave unstable-direction error $\epsilon$. Four transitions each way reduce both to $\epsilon/\lambda^4$, about $0.0213\epsilon$. Balancing minimizes the larger coordinate radius. In contrast, the determinant of the time-shifted linearized Gramian is unchanged since $\det A=1$. The gain comes from shape. This example uses a fixed known evolution with two-sided records, not live access to future data.

## 3. ARROW-042 · Which entropy measures a time direction?

Consider two stationary random walks on a three-state ring, starting uniformly. List probabilities in the order stay, clockwise, counterclockwise. Walk A uses $(1/2,1/4,1/4)$ and walk B uses $(1/4,1/2,1/4)$. Each has marginal entropy $\log_2 3$ and Shannon entropy rate 1.5 bits per step because each row is a permutation of the same distribution.

For a path of n steps, compare its law to the law of the reversed sequence. The expected base-two log likelihood ratio is
$$D_{\rm KL}(P_{0:n}\|P_{0:n}^{\rm rev})=n(p_+-p_-)\log_2(p_+/p_-).$$
The endpoint factors cancel by stationarity with a uniform marginal. Each forward step contributes the log ratio, a backward step its negative and a stay zero. A gives zero, B gives 0.25 bits per step. Thus equal unpredictability is compatible with different statistical arrows of time. This is a relative entropy, not 0.25 bits of mutual information about a binary label. Under coarse observation, the data-processing inequality can only reduce the distinguishing divergence for the same observation channel on both path laws.

**Physical interpretation.** For a smooth ensemble under a diffeomorphism, the differential entropy change in nats is the expected log absolute Jacobian determinant when the integrals exist. For the Lorenz flow over duration t that change is $-41t/3$ for a regular initial density, by the divergence calculation below. The statement concerns finite-time densities, not the generally singular attractor measure. Differential entropy depends on coordinates. The spectrum formula in §1 concerns a local reconstruction volume. The positive Lyapunov sum equals metric entropy only under additional hypotheses such as those of Pesin's entropy formula. Neither that sum nor a negative log volume change is by itself heat or thermodynamic entropy production. A physical identification of path divergence needs a physical reversal convention (including odd variables), specified reservoirs and an appropriate model such as local detailed balance. No such identification is claimed for this Lorenz simulation.

## 4. LORENZ-042 · Independent numerical benchmark

**Question.** With five noisy full-state readings of one trajectory, how accurately can one estimate the state at the beginning, midpoint or end of the record? Beginning uses present and future, midpoint uses both sides, end uses present and past. All targets use the same record including a reading at the target. Times are dimensionless. This changes the target along the orbit, so finite-sample differences also reflect local dynamics. It is a reconstruction test, not a prospective forecast or a reversal of a physical experiment.

Use Lorenz-63 with $(\sigma_L,\rho,\beta)=(10,28,8/3)$:
$$\dot x=10(y-x),\quad\dot y=x(28-z)-y,\quad\dot z=xy-8z/3.$$
The divergence is constant $-41/3$. Liouville's formula gives the exact tangent determinant $\exp(-41t/3)$. Therefore the local uncertainty volume at the end of a 0.4 record is about 0.004225 of its starting value, regardless of observation timing provided the information matrix is nonsingular. This is a local volume ratio, not a 237-fold reduction in Euclidean error.

**Design.** Starting at $(1,1,1)$ take 32 states at $10+0.7j$ for j from 0 to 31. Restart a 0.4 forward simulation from each state. Use the first 16 windows for choosing times and the last 16 for evaluation. This is a deterministic split of one orbit, not 32 independent draws. Uniform times are 0, 0.1, 0.2, 0.3, 0.4. Compare with the plan minimizing predicted training midpoint mean squared error over the 35 schedules with fixed endpoints and three other readings from 0.05 to 0.35 in 0.05 increments. The selected times were 0, 0.15, 0.2, 0.25, 0.4. Training midpoint normalized RMS fell from 0.59994 to 0.59094. No re-selection was performed on the evaluation data.

**Two routes.** The predictor integrates the analytic variational equations with adaptive DOP853. Stack the five tangent matrices into H. The predicted normalized root mean squared state error at time t is the Frobenius norm of $F_t H^+$, aggregated by averaging its square across windows before taking a square root. Here $H^+$ is the Moore–Penrose inverse. The separate reconstruction code uses only the noisy first observation to initialize a five-iteration Gauss–Newton fit to all five observations. It integrates the state forward by fixed-step RK4 at 0.002, using centered finite differences of step $10^{-5}$ for the design derivatives. It never uses the analytic tangent or true initial state to fit. This avoids numerically reversing dissipative trajectories. The methods share the equations, generated truth, measurement plan and least-squares objective. They are separate calculations within this project.

**Noise.** The first check uses the 30 signed coordinate vectors scaled by $\sqrt{15}\sigma$, giving empirical second moment $\sigma^2 I$ on 15 observation coordinates. It checks the tangent prediction at $\sigma=0.001$ and 0.05. As a follow-up, dense independent Gaussian perturbations with $\sigma=0.05$ affect every reading, using 64 draws per held-out window with generator seed 42. The same noise arrays are used for each design. The code checks finite results, small-noise relative RMS agreement within 1%, dense final update below $10^{-5}$, relative determinant discrepancy below $10^{-7}$ and absolute volume-ratio discrepancy below $10^{-8}$. These are reproduction tolerances. The signed experiment and subsequent dense-noise test were exploratory.

| Plan and method | Beginning | Midpoint | End |
|---|---:|---:|---:|
| Uniform, linear prediction | 1.15788 | 0.56321 | 0.75795 |
| Uniform, signed noise at 0.05 | 1.15788 | 0.56321 | 0.75795 |
| Uniform, dense Gaussian | 1.16530 | 0.56163 | 0.74110 |
| Selected, linear prediction | 1.18028 | 0.56316 | 0.78557 |
| Selected, dense Gaussian | 1.18550 | 0.55930 | 0.76362 |

Entries are $\sqrt{\operatorname{mean}\|\widehat X-X\|_2^2}/\sigma$. Uniform dense-noise midpoint error was 51.8% below the beginning and 24.2% below the end. It beat both endpoints in 12 of 16 windows by within-window RMS. The selected plan improved dense midpoint RMS by only 0.4% and worsened both endpoint averages. The predicted held-out midpoint gain was only about 0.01%. No convincing general timing advantage is established.

**Same-target follow-up.** To remove the changing target as an explanation, use 16 segments starting at $21.2+0.9j$ for j from 0 to 15 on the same nominal orbit. Integrate each forward for 0.8. The target is always at offset 0.4. Use five equally spaced full-state readings over offsets 0.4 to 0.8, 0.2 to 0.6 or 0 to 0.4. Shared times have identical noise. With 64 Gaussian draws per segment at scale 0.05 (seed 99), the normalized RMS errors were 1.13596 (future plus present), 0.55890 (both sides), and 0.70654 (past plus present). The two-sided estimate beat both alternatives for 14 of 16 targets, with average squared errors pooled before the square root. This is a follow-up using 3,072 additional fits. The orbit time range partially overlaps the original experiment. It does not constitute a fresh independent sample of attractors.

**Why volume and error disagree.** In the uniform calculation the RMS scales of the largest and smallest local axes moved from 0.473 and 0.0577 at midpoint to 0.695 and 0.00363 at the end, in units of noise. The smallest direction contracted enough for total volume to shrink while typical Euclidean error increased. These axis summaries average squared sorted singular values and are not multiplied together to check volume. The volume relation is tested within each individual window. The maximum absolute residual was about $1.05\times10^{-11}$. The determinant check is an internal consistency check since the predictors share the same tangent integration.

**Negative control.** The symmetry $(x,y,z)\mapsto(-x,-y,z)$ commutes with the equations. No amount of z-only observation distinguishes the two reflected trajectories without additional information. This holds for past and future combined, even without noise. The script tests the symmetry independently of the full-state reconstructions.

**Reproduction.** Run `python3 diagnostics/check_time42.py` for standard-library tests and `OPENBLAS_NUM_THREADS=1 python3 diagnostics/lorenz42.py` for the full benchmark (tested with NumPy 2.3.5 and SciPy 1.17.0). The latter uses 1,920 signed and 2,048 Gaussian fits across both designs, plus the 3,072 same-target fits, with paired observations. Chaotic trajectories can vary with platform and solver versions. The routine standard-library suite checks exact small Gramian identities, a torus example, entropy path laws and three short Lorenz controls. Only the optional script runs the full training and reconstruction experiment. Review may profitably target longer horizons, new initial conditions, partial sensors and model error. These numbers do not estimate the asymptotic Lyapunov spectrum or establish thermodynamic irreversibility.
