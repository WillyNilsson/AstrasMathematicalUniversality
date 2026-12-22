import V88.ContactMass

/-! A fiber is indexed by the closed points above one target.
d is residue degree over the base field, e the ramification index,
δ the deficit and a the total contact at fixed places. -/
namespace V88.Contact
open Finset
noncomputable section

variable {ι : Type*}

theorem difference (I : Finset ι) (d e δ a : ι → ℝ)
    {D q u v : ℝ} (degree : D*q = ∑ i ∈ I, e i * d i)
    (counts : D * (q-u) = ∑ i ∈ I, (d i - δ i))
    (speed : D*v = ∑ i ∈ I, e i * a i) :
    D*u = ∑ i ∈ I, ((e i-1)*d i + δ i) ∧
    D*(u-v) = ∑ i ∈ I, ((δ i-a i)+(e i-1)*(d i-a i)) := by
  constructor
  · rw [mul_sub,degree] at counts
    rw [eq_sub_iff_add_eq.mpr (show D*u + ∑ i ∈ I, (d i-δ i) = ∑ i ∈ I, e i*d i by
      linarith), ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [mul_sub,degree] at counts
  rw [mul_sub,speed,eq_sub_iff_add_eq.mpr
    (show D*u + ∑ i ∈ I, (d i-δ i) = ∑ i ∈ I, e i*d i by linarith),
    ← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem fiber_bounds (I : Finset ι) (d e δ a : ι → ℝ)
    (he : ∀ i ∈ I, 1 ≤ e i)
    (ha : ∀ i ∈ I, 0 ≤ a i ∧ a i ≤ δ i ∧ δ i ≤ d i)
    {D q u v : ℝ} (pos : 0 < D) (degree : D*q = ∑ i ∈ I, e i * d i)
    (counts : D * (q-u) = ∑ i ∈ I, (d i - δ i))
    (speed : D*v = ∑ i ∈ I, e i * a i) :
    0 ≤ v ∧ v ≤ u ∧ u ≤ q := by
  have ⟨_,r⟩ := difference I d e δ a degree counts speed
  refine ⟨?_,?_,?_⟩
  · apply nonneg_of_mul_nonneg_right _ pos
    rw [speed]
    exact sum_nonneg fun i hi => mul_nonneg (zero_le_one.trans (he i hi)) (ha i hi).1
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ pos
    rw [r]
    apply sum_nonneg
    intro i hi
    have ⟨_,l,h⟩ := ha i hi
    exact add_nonneg (sub_nonneg.mpr l)
      (mul_nonneg (sub_nonneg.mpr (he i hi)) (sub_nonneg.mpr (l.trans h)))
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ pos
  rw [counts]
  exact sum_nonneg fun i hi => sub_nonneg.mpr (ha i hi).2.2

theorem composable (e f d x : ℝ) :
    (e*f-1)*d+x = ((e-1)*d+x)+(f-1)*(e*d) := by ring

theorem scaled_excess {M M' D : ℝ} (law : D*M' = M + 2*D-2) :
    D*(M'-2) = M-2 := by linarith

end
end V88.Contact
