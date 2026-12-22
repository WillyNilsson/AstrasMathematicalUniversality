import V88.DiskView

/-! For every exterior point there is exactly one partner.
The partner lies in the disk at the center belonging to the map. -/
namespace V88.View
open Finset
noncomputable section

abbrev Point := Option ℂ

def partner (c : ℂ) : Point → Point
  | none => some c
  | some z => if z = c then none else some (c+(z-c)⁻¹)

theorem exchange (c : ℂ) (z : Point) :
    partner c (partner c z) = z := by
  cases z with
  | none => simp [partner]
  | some z =>
    by_cases hz : z = c
    · simp [partner,hz]
    have hn := sub_ne_zero.mpr hz
    have ne : c+(z-c)⁻¹ ≠ c := by simp [hn]
    simp [partner,hz,ne,add_sub_cancel_left]

theorem same_record (c : ℂ) (z : Point) :
    quadratic c (partner c z) = quadratic c z := by
  cases z with
  | none => simp [quadratic,partner]
  | some z =>
    by_cases hz : z = c
    · simp [partner,quadratic,hz]
    have hn := sub_ne_zero.mpr hz
    have ne : c+(z-c)⁻¹ ≠ c := by simp [hn]
    simp [partner,quadratic,hz,ne,add_comm (z-c)⁻¹]

theorem folded {c : ℂ} {z : Point} (e : exterior c z) :
    ¬exterior c (partner c z) := by
  cases z with
  | none =>
    simp [partner,exterior]
  | some z =>
    change 1 < ‖z-c‖ at e
    have ne : z ≠ c := by rintro rfl; simp at e; linarith
    simp [partner,exterior,ne,norm_inv]
    exact (inv_lt_one_of_one_lt₀ e).le

theorem fiber_eq (c : ℂ) (z t : Point) :
    quadratic c z = quadratic c t ↔ t = z ∨ t = partner c z := by
  refine ⟨?_,?_⟩
  · intro h
    cases z with
    | none =>
      cases t with
      | none => exact Or.inl rfl
      | some t =>
        by_cases ht : t = c
        · exact Or.inr (by simp [partner,ht])
        simp [quadratic,ht] at h
    | some z =>
      by_cases hz : z = c
      · subst z
        cases t with
        | none => exact Or.inr (by simp [partner])
        | some t =>
          by_cases ht : t = c
          · exact Or.inl (by simp [ht])
          simp [quadratic,ht] at h
      cases t with
      | none => simp [quadratic,hz] at h
      | some t =>
        by_cases ht : t = c
        · simp [quadratic,ht,hz] at h
        have nz := sub_ne_zero.mpr hz
        have nt := sub_ne_zero.mpr ht
        simp [quadratic,hz,ht] at h
        have pol : ((z-c)-(t-c))*((z-c)*(t-c)-1)=0 := by
          field_simp at h
          linear_combination h
        rcases mul_eq_zero.mp pol with h₁|h₂
        · exact Or.inl (congrArg some (sub_left_inj.mp (sub_eq_zero.mp h₁)).symm)
        right
        rw [partner,ite_eq_right hz]
        apply congrArg some
        have hu : t-c = (z-c)⁻¹ := eq_inv_of_mul_eq_one_right (sub_eq_zero.mp h₂)
        rw [← hu,add_sub_cancel]
  rintro (rfl|rfl)
  · rfl
  exact (same_record c z).symm

end
end V88.View
