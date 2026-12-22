import V88.UnitJoin
import V88.UnitReal

/-! A short exact unit or an approximation by a rational multiple
plus an even vector. The two alternatives may overlap. -/
namespace V88.UnitRow
open Ascent
noncomputable section

variable {X : Type} [Fintype X] [Nonempty X]

theorem choice (u D : X → ℤ) {q : ℝ} (pq : 0 < q)
    (hc : (Fintype.card X : ℝ) = q^4) (hd : ‖vec D‖ = q) :
    (∃ h : X → ℤ, ‖vec h‖ ≤ 128*q^23 ∧ h ⬝ᵥ u = 0 ∧ h ⬝ᵥ D = 1) ∨
    (∃ c : ℚ, ∃ z : X → ℤ, 0 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 1 ∧
      ‖vec D - (2:ℝ) • ((c:ℝ) • vec u + vec z)‖ < 2*q/3) := by
  let R := 8*q^11
  have pos : 0 < R := by unfold R; positivity
  by_cases test : ∀ p : ℕ, 2 ≤ p → ∃ z ∈ rows u D R 1, ¬ (p:ℤ) ∣ z
  · left
    obtain ⟨h,hh,eu,ed⟩ := join u D pos test
    exact ⟨h,hh.trans_eq (by rw [hd]; unfold R; ring),eu,ed⟩
  right
  push Not at test
  obtain ⟨p,hp,dvd⟩ := test
  obtain ⟨t,close,valid⟩ := phase hp
  have gap : (Fintype.card X : ℝ)^3/R < q/6 := by
    rw [hc]
    unfold R
    field_simp
    norm_num
  have trivial_on (h : X → ℤ) (small : ‖vec h‖ ≤ R) (kill : h ⬝ᵥ u = 0) :
      integral (t * ((h ⬝ᵥ D : ℤ):ℝ)) :=
    valid _ (dvd _ ⟨h,by simpa using small,kill,rfl⟩)
  obtain ⟨c,z,lo,hi,near⟩ := rat u D pos trivial_on gap
  exact ⟨c,z,lo,hi,half close hd near⟩

end
end V88.UnitRow
