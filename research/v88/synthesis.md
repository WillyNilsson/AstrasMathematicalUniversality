# V88 · What can actually be shared?

**Reader's guide through AC.** The foundational question is whether two different arithmetic arguments merely use similar language or can run on the same underlying data. The strongest comparison here fixes an entire family of distributions, including how one local price evaluates many tensors together. The proofs of that comparison are by hand, under explicit external dependencies. A separate [Lean track](lean/README.md) checks parts of the interface using the original definitions.

## 1 · Three levels of agreement

Think of an array with its indices held at different points in the plane. The global geometry assigns it a cost. A local rule also sees divisibility at a prime or size at an infinite place. The product estimate limits the total improvement the finite places can obtain. The two sources organize this information differently.

| What is fixed in advance | What the comparison supplies | Limits |
|---|---|---|
| A homogeneous, curved AAC geodesic functional | After one calibration, [an actual OpenAI geometric price in Lean](cold.md) on the fraction field, with prescribed direct sums on all finite supports. | A geometric price alone does not assert an arithmetic estimate. |
| A homogeneous global geometry $H$ over one number field | [Two-way comparison](bidirectional.md) of the pinned AAC Liouville condition and the absolute-sum system of finite-place inequalities. [Arithmetic comparison](comparison.md) identifies when one prescribed geometry supplies both inputs. | No uniqueness of global geometries. No equality asserted between individual optimizers and their pointwise supremum. |
| $H$, a rate $\lambda$ and a family of finite-place probabilities on whole-plane prices | [A completion criterion](completion.md), [rational proof](keptlaws.md), [field transfer](lawtower.md) and [number-field variant](numberlaws.md). Under their hypotheses, the entire chosen family meeting the expected absolute-sum estimate can be retained in a simultaneous adelic comparison. | This is a hand theorem. It does not prescribe unrelated choices made at other rates, nor a joint coupling of samples at different primes. |

With **all** the ground laws already prescribed, the [comparison over larger fields](allplaces.md) has a unique extension subject to the given geometric extension, equivariance and the local-degree mixture. The archimedean step uses [a real-to-complex extension](complexlift.md) and [the operation estimate](archoperation.md). This is separate from the existence of an archimedean completion starting with only the finite laws.

Here “pinned AAC” refers to the [source revision](lean/README.md), not to a revision of any external statement. The finite-place probabilities are on coefficient-field functions. An AAC local function on an auxiliary algebra supplies such a function by restriction. The estimate must hold **in expectation for the prescribed probabilities**. An arbitrary single local price has no such guarantee.

## 2 · The criterion for retaining the finite laws

For integral $T$ at positions $y$, define a loss at a large placement by
$$
 L_v(T)=\lim_{t\to\infty}
 \frac{tH(T;y)-\mathbb E_{\mu_v} P(T;ty)}{\lambda}.
$$
At an infinite place $z$, let $c_z(T)$ measure the best exponential rate of the Frobenius error in subtracting a tensor from $T^m$ whose geometric cost is smaller by a fixed positive amount per copy. Here is the [exact definition](reverse.md). Factor out any displayed independent shared labels of sizes $l_j$ from $T$. Then the test is
$$
 \sum_{v\in I} n_v L_v(T)+\frac12\sum_j\log l_j
 \le \sum_{z\mid\infty} n_z c_z(T).
$$
All finite lists $I$, all tensors and placements, and the empty label list are included. The weights $n_v$ are the usual local degrees divided by the field degree. The subtractions need not preserve the labels.

The half-log term is forced by the archimedean direct-sum width. The main work is recovering this term from an estimate that has only the ordinary sum of absolute values on the right, while preserving the original finite laws. A signed contraction must work on the true tensor, on many substitutions, and at every infinite embedding at once. The proof takes a minimum **separately for each local sample** before integrating, then removes the resulting cap by monotone convergence. Once this is done only the infinite laws remain to be selected.

## 3 · Why laws, and why the field matters

[Individual extensions](localorbit.md) can be compared using the trace. At a fixed prime the ambiguity before imposing the global bound consists of the field symmetries preserving that prime. When extending a specified geometry the possible symmetries are further constrained. [The finite-law result](fieldlaws.md) gives a unique lift with the required symmetry over a finite Galois field. The local-degree mixture that returns the original law is forced even by the scalar cases of the lifted inequality.

[One consequence](orbitmass.md) is conditional on the geometry having several conjugates. At a completely split prime every admissible law then has several distinguishable components. An individual sample determines which component it came from. A deterministic admissible family at almost all primes would force uniqueness of extension of the global geometry. We do not know that the premise holds, nor do we have a counterexample to uniqueness.

## 4 · Provenance and review order

1. Read [the source comparison](comparison.md) for Eto v2, Gehring, Rodgers and the two primary developments. The rational modular-to-blocked implication and the existence of shared arithmetic geometries are earlier results. The focus here is the stronger prescription of already chosen data.
2. Check [the Lean reduction of the actual weighted condition](groundtests.md) and [the local identification](finite.md). The latter includes hand steps. The small-prime condition, scalar conventions and all wire equalities matter.
3. Review [completion](completion.md), then [keptlaws](keptlaws.md). The high-risk dependencies are the binary extraction result of Rodgers R1, signed amplification and local selection in R2. The broader [field adaptation](extractionfield.md) is separate and uses the OpenAI geodesic extension and curvature theorems.
4. Review the [trace and power argument](lawtower.md), especially the order of the four limits. [Checks and handoffs](checks.md) distinguish the finite controls from the proofs.

## 5 · Outstanding questions

Does ordinary geometry or modularity alone force the needed arithmetic stability? [A test using only ordinary distance](window.md) and [the binary perimeter version](realperimeter.md) turn that question into a quantitative perturbation problem. Can we prove those bounds without assuming an equivalent arithmetic comparison? Does the unlabelled envelope actually coincide, tensor by tensor, with the [whole-plane maximum](anchors.md)? How much choice remains in the archimedean laws?

These are questions about the mathematical interface. There is no claim of identifying how the two research teams made their discoveries, of proving a general unification of mathematics, or of independently verifying their downstream results.

## 6 · What one finite prime can reveal, through CB

A more recent line asks whether **separately optimized** local observations can tell us about the shared structure, even when the optimizing rule itself is hidden. Assume the [one-prime inequality (49)](tracegap.md) on all integral arrays for the fixed homogeneous rule and compact family.

* [Product comparisons](frequencyjoint.md) test whether the same optimizer works on several inputs. At a completely split prime, [complementary trace inputs](tracegap.md) detect precisely whether the ordinary rule extends uniquely to that field. If multiple extensions exist, some two inputs receive strictly better separate optima.
* [A finite grid](lossgrid.md) uses exact first-order losses over the original field to recover ordinary readings on any given finite list upstairs, up to a single field symmetry. It checks consistency from the observations and gives an error identity. It assumes access to exact real-valued losses.
* [One specially chosen tensor](markers.md) has a stronger effect. Finite loss on its trace forces an actual compatible extension under the chosen global bound. The minimum number of ground prices needed on its entire scalar catalogue equals the number of orbits of places under symmetries preserving the ordinary extension.

These are hand results using the local trace and extension argument, with [first-order](frequencychecks.md), [matching](tracegapchecks.md) and [finite recovery](lossgridchecks.md) components in Lean. They do not establish that nonunique ordinary extensions exist. An admissible distribution, a price attaining a sharp bound on one input and a price attaining all sharp bounds are three different requirements.
