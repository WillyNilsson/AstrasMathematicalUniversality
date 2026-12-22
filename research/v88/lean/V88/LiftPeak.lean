import V88.LiftCompact

/-! A sufficient condition for order to pass upstairs. Equality of
one orbit maximum is enough if the upper rule at that maximum is
unique as a function. -/
namespace V88.LiftOrder
open Finset Filter
noncomputable section

variable {X I : Type*} [Fintype I]

theorem peak {a : I → X → ℝ} {b : X → ℝ} {Z : X} {j : I}
    (maxi : ∀ i, a i Z ≤ a j Z)
    (unique : ∀ i, a i Z = a j Z → a i = a j)
    (tight : b Z = a j Z)
    (compare : ∀ (x : X) (n : ℕ), ∃ i, n*b Z + b x ≤ n*a i Z + a i x) :
    ∀ x, b x ≤ a j x := by
  intro x
  by_contra! h
  have large (i : I) : ∀ᶠ n : ℕ in atTop, n*a i Z + a i x < n*b Z + b x := by
    rcases (maxi i).eq_or_lt with e|lt
    · rw [unique i e,tight]
      exact Eventually.of_forall fun _ => by linarith
    have d := sub_pos.mpr lt
    obtain ⟨k,hk⟩ := exists_nat_gt ((a i x-b x)/(a j Z-a i Z))
    filter_upwards [eventually_ge_atTop k] with n hn
    have r := (div_lt_iff₀ d).mp (hk.trans_le (Nat.cast_le.mpr hn))
    rw [tight]
    linarith
  obtain ⟨n,hn⟩ := (eventually_all.mpr large).exists
  obtain ⟨i,hi⟩ := compare x n
  exact (hn i).not_ge hi

end
end V88.LiftOrder
