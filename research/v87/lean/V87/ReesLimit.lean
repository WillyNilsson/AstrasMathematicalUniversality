import V87.Rees
import V87.Height

/-!
Comparison at one fixed prime in the scaled geometry of Rees filtrations.

In the notation of abc-lean's New/Foundations/Place/Pairing.lean, the
local object at depth n is Ξₙ ∔ redₙ(x). Its origin Ξₙ is the adic
filtration. We take distances after magnifying x by k!, dividing the
distances by k!, and taking the ultralimit in n before the one in k.
The order matches FiltrationPairing.ofTower and .atScales.

The limiting distances refer only to these scaled Rees filtrations.
No claim about distances after ordinary reduction modulo a prime or
about an equivalence of the two larger arithmetic theories is made.
-/

open CatZeroCone CatZeroCone.Ultralimit Filter Topology
open NumberField IsDedekindDomain Discrete ModP FiltrationCone
open scoped NNReal RealInnerProductSpace

namespace V87

noncomputable section

/-- The order matters. For almost all k the assertion must hold for
almost all n, with the second exceptional set allowed to depend on k. -/
def reesFilter : Ultrafilter (ℕ × ℕ+) :=
  (hyperfilter ℕ).bind fun k => (hyperfilter ℕ+).map (Prod.mk k)

theorem eventually_reesFilter {p : ℕ × ℕ+ → Prop} :
    (∀ᶠ i in reesFilter, p i) ↔ ∀ᶠ k in hyperfilter ℕ, ∀ᶠ n in hyperfilter ℕ+, p (k, n) := by
  change (∀ᶠ i in Filter.bind (↑(hyperfilter ℕ) : Filter ℕ)
    (fun k => Filter.map (Prod.mk k) (hyperfilter ℕ+)), p i) ↔ _
  simp only [eventually_bind, eventually_map]

private theorem iterated {u : ℕ × ℕ+ → ℝ} {a : ℕ → ℝ} {c : ℝ}
    (outer : Tendsto a (hyperfilter ℕ) (𝓝 c))
    (inner : ∀ k, Tendsto (fun n => u (k, n)) (hyperfilter ℕ+) (𝓝 (a k))) :
    Tendsto u reesFilter (𝓝 c) := by
  refine tendsto_order.2 ⟨fun b hb => eventually_reesFilter.2 ?_,
    fun b hb => eventually_reesFilter.2 ?_⟩
  · filter_upwards [(tendsto_order.1 outer).1 b hb] with k hk
    exact (tendsto_order.1 (inner k)).1 b hk
  · filter_upwards [(tendsto_order.1 outer).2 b hb] with k hk
    exact (tendsto_order.1 (inner k)).2 b hk

private theorem outer_limit {a : ℕ → ℝ} {c : ℝ} (h : Tendsto a (hyperfilter ℕ) (𝓝 c)) :
    Tendsto (fun i : ℕ × ℕ+ => a i.1) reesFilter (𝓝 c) :=
  iterated h (fun _ => tendsto_const_nhds)

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L}
  (P : HeightOneSpectrum (𝓞 L)) (x y : X)

private abbrev adic (X : FiltrationCone L) (n : ℕ+) :=
  PlaceModule.adicFiltration (𝓞 L) Unit (X.lattices P).place n

private abbrev reduceAt (X : FiltrationCone L) (n : ℕ+) :=
  ((X.lattices P).reduction n).subspaceHom (ι := Unit)

private def scale (k : ℕ) : ℝ≥0 := k.factorial

private theorem scale_pos (k : ℕ) : 0 < scale k := NNReal.factorial_pos k

/-- The actual local distances in abc-lean at stage (k,n). -/
def reesStage (i : ℕ × ℕ+) : ℝ :=
  let q := scale i.1
  let R (u : X) := (X.lattices P).reesFiltration (q • u.out i.1) i.2
  dist (R x) (R y) / (q : ℝ)

private def charge (i : ℕ × ℕ+) : ℝ :=
  let q := scale i.1
  let red := RealFiltration.map (reduceAt P X i.2)
  let o := q⁻¹ • adic P X i.2
  ⟪red (y.out i.1), o ∔ red (x.out i.1)⟫ - ⟪red (y.out i.1), o⟫

private theorem stage_eq (i : ℕ × ℕ+) :
    let red := RealFiltration.map (reduceAt P X i.2)
    let o := (scale i.1)⁻¹ • adic P X i.2
    reesStage P x y i = dist (o ∔ red (x.out i.1)) (o ∔ red (y.out i.1)) := by
  dsimp only [reesStage]
  rw [div_eq_inv_mul, ← NNReal.coe_inv, ← CatZeroCone.dist_smul_smul]
  simp only [PlaceModule.IntegralStructure.reesFiltration, RealFiltration.map_smul,
    smul_coneAdd, inv_smul_smul₀ (scale_pos i.1).ne']

private theorem charge_tendsto :
    Tendsto (charge P x y) reesFilter (𝓝 (P.pairing.pair y x)) := by
  have large := (X.lattices P).pairing.tendsto_atScales scale_pos
    y.represents_out x.represents_out
  refine iterated large fun k => ?_
  have small := (FiltrationPairing.tendsto_ofTower (scale k • x.out k) (y.out k)
    (reduceAt P X) (adic P X)).div_const (scale k : ℝ)
  refine small.congr fun n => ?_
  dsimp only [charge]
  rw [div_eq_inv_mul, mul_sub, ← NNReal.coe_inv, ← CatZeroCone.inner_smul_right,
    ← CatZeroCone.inner_smul_right, smul_coneAdd, RealFiltration.map_smul,
    inv_smul_smul₀ (scale_pos k).ne']

private theorem stage_short (i : ℕ × ℕ+) :
    reesStage P x y i ≤ dist (x.out i.1) (y.out i.1) := by
  rw [stage_eq]
  rw [coneAdd_comm ((scale i.1)⁻¹ • _), coneAdd_comm ((scale i.1)⁻¹ • _)]
  exact (dist_coneAdd_right_le ..).trans (RealFiltration.dist_map_le ..)

private theorem stage_nonneg (i : ℕ × ℕ+) : 0 ≤ reesStage P x y i :=
  div_nonneg dist_nonneg (scale i.1).coe_nonneg

private theorem exists_limit : ∃ d : ℝ, Tendsto (reesStage P x y) reesFilter (𝓝 d) := by
  have cap := (outer_limit (x.represents_out.tendsto_dist y.represents_out)).eventually
    (gt_mem_nhds (show dist x y < dist x y + 1 by linarith))
  have mem : (↑(reesFilter.map (reesStage P x y)) : Filter ℝ) ≤
      𝓟 (Set.Icc 0 (dist x y + 1)) := by
    rw [Ultrafilter.coe_map, le_principal_iff]
    change ∀ᶠ i in reesFilter, reesStage P x y i ∈ Set.Icc 0 (dist x y + 1)
    filter_upwards [cap] with i hi
    exact ⟨stage_nonneg P x y i, (stage_short P x y i).trans hi.le⟩
  obtain ⟨d, _, hd⟩ := isCompact_Icc.ultrafilter_le_nhds _ mem
  exact ⟨d, hd⟩

/-- A scalar distance obtained by the iterated limit of scaled Rees distances. -/
def reesDistance : ℝ := (exists_limit P x y).choose

theorem reesStage_tendsto :
    Tendsto (reesStage P x y) reesFilter (𝓝 (reesDistance P x y)) :=
  (exists_limit P x y).choose_spec

theorem reesDistance_nonneg : 0 ≤ reesDistance P x y :=
  ge_of_tendsto' (reesStage_tendsto P x y) (stage_nonneg P x y)

theorem reesDistance_le : reesDistance P x y ≤ dist x y :=
  le_of_tendsto_of_tendsto' (reesStage_tendsto P x y)
    (outer_limit (x.represents_out.tendsto_dist y.represents_out)) (stage_short P x y)

theorem reesDistance_symm : reesDistance P x y = reesDistance P y x := by
  refine tendsto_nhds_unique ((reesStage_tendsto P x y).congr ?_) (reesStage_tendsto P y x)
  intro i
  simp only [reesStage, dist_comm]

theorem reesDistance_triangle (z : X) :
    reesDistance P x z ≤ reesDistance P x y + reesDistance P y z := by
  refine le_of_tendsto_of_tendsto' (reesStage_tendsto P x z)
    ((reesStage_tendsto P x y).add (reesStage_tendsto P y z)) ?_
  intro i
  dsimp only [reesStage]
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle ..) (scale i.1).coe_nonneg

/-- The arithmetic pairing is jointly controlled by the generic metric
in its first argument and the actual scaled Rees distance in its second.
No arithmetic height enters this estimate. -/
theorem rees_four (z w : X) :
    P.pairing.pair x z - P.pairing.pair y z - P.pairing.pair x w + P.pairing.pair y w ≤
      dist x y * reesDistance P z w := by
  have a := (charge_tendsto P z x).sub (charge_tendsto P z y)
  have b := (a.sub (charge_tendsto P w x)).add (charge_tendsto P w y)
  have c := (outer_limit (x.represents_out.tendsto_dist y.represents_out)).mul
    (reesStage_tendsto P z w)
  refine le_of_tendsto_of_tendsto' b c fun i => ?_
  let f := RealFiltration.map (reduceAt P X i.2)
  let o := (scale i.1)⁻¹ • adic P X i.2
  have h := (inner_sub_sub_add_le_dist_mul_dist (f (x.out i.1)) (f (y.out i.1))
    (o ∔ f (z.out i.1)) (o ∔ f (w.out i.1))).trans
      (mul_le_mul_of_nonneg_right (RealFiltration.dist_map_le ..) dist_nonneg)
  rw [stage_eq]
  dsimp only [charge, o, f] at h ⊢
  linarith only [h]

private theorem stage_bounds (i : ℕ × ℕ+) :
    let D := dist (x.out i.1) (y.out i.1) ^ 2 - reesStage P x y i ^ 2
    let E := charge P x y i - ⟪y.out i.1, x.out i.1⟫
    2 * E ≤ D ∧ (dist (x.out i.1) (y.out i.1) - reesStage P x y i) ^ 2 ≤ 2 * E := by
  rw [stage_eq]
  exact movedRay_bounds (RealFiltration.isNormPreservingContraction_map (reduceAt P X i.2))
    ((scale i.1)⁻¹ • adic P X i.2) (x.out i.1) (y.out i.1)

/-- The scaled distance loss is controlled by one ordered local
pairing, and controls it back. The constant does not depend on either
of the two indices k and n used in the definition. -/
theorem reesDistance_loss :
    let D := dist x y ^ 2 - reesDistance P x y ^ 2
    let E := P.pairing.pair y x - ⟪y, x⟫
    2 * E ≤ D ∧ (dist x y - reesDistance P x y) ^ 2 ≤ 2 * E := by
  have g := (outer_limit (x.represents_out.tendsto_dist y.represents_out)).pow 2
  have D := g.sub ((reesStage_tendsto P x y).pow 2)
  have E := (charge_tendsto P x y).sub (outer_limit (y.represents_out.tendsto_inner x.represents_out))
  have A := (outer_limit (x.represents_out.tendsto_dist y.represents_out)).sub
    (reesStage_tendsto P x y)
  exact ⟨le_of_tendsto_of_tendsto' (E.const_mul 2) D (fun i => (stage_bounds P x y i).1),
    le_of_tendsto_of_tendsto' (A.pow 2) (E.const_mul 2)
      (fun i => (stage_bounds P x y i).2)⟩

/-- Equality in either one of the ordered pairing tests detects
preservation of the entire distance between this pair of points. -/
theorem reesDistance_eq_iff :
    reesDistance P x y = dist x y ↔ P.pairing.pair y x = ⟪y, x⟫ := by
  obtain ⟨lower, upper⟩ := reesDistance_loss P x y
  constructor
  · intro eq
    exact le_antisymm (by rw [eq] at lower; linarith only [lower])
      (P.pairing.inner_le_pairing ..)
  · intro eq
    rw [eq, sub_self, mul_zero] at upper
    have e := sq_eq_zero_iff.mp (le_antisymm upper (sq_nonneg _))
    exact (sub_eq_zero.mp e).symm

/-- Saturation is symmetric even though the pairing itself need not be. -/
theorem pairing_exact_comm :
    P.pairing.pair y x = ⟪y, x⟫ ↔ P.pairing.pair x y = ⟪x, y⟫ := by
  rw [← reesDistance_eq_iff, ← reesDistance_eq_iff, reesDistance_symm P x y, dist_comm x y]

/-- At each prime the scaled Rees geometry preserves all distances
between information points, including pairs that are not independent. -/
theorem reesDistance_info_eq {α β : Type} (X : FiltrationCone L)
    (P : HeightOneSpectrum (𝓞 L)) (f : SampleSpace → α) (g : SampleSpace → β) :
    reesDistance P (info X f) (info X g) = dist (info X f) (info X g) :=
  (reesDistance_eq_iff ..).2 (pairing_info_eq X P g f)

end
end V87
