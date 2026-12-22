import V88.ReadExp

/-! The exact ratio for all integer linear pencils in the allowed
range, under one simultaneous implication for short readings. -/
namespace V88.ReadRank
open Finset Real
noncomputable section

theorem floor {x : ℤ} {u : ℝ} (p : (x:ℝ) ≤ u) : x ≤ (⌊u⌋₊:ℤ) := by
  by_cases z : x ≤ 0
  · exact z.trans (by positivity)
  have eq : (x.toNat:ℤ) = x := by omega
  have f : (x.toNat:ℝ) ≤ u := by
    have e : (x.toNat:ℝ) = x := by exact_mod_cast eq
    rwa [e]
  have t := Nat.le_floor f
  omega

variable {X R C : Type} [Fintype X] [Fintype R] [Fintype C]

theorem all_matrices {A s h : ℝ} (pa : log 3 ≤ A) (ps : 0 ≤ s) (ph : 0 ≤ h)
    (U D : X → ℤ)
    (see : ∀ a : X → ℤ, ((∑ i, |a i| : ℤ):ℝ) ≤ exp (2*s*A) →
      a ⬝ᵥ U = 0 → a ⬝ᵥ D = 0)
    (height : ∀ x, |(U x:ℝ)| ≤ exp (h*A))
    (L : R → C → X → ℤ) (small : ∀ i, (magnitude L i:ℝ) ≤ exp (s*A)) :
    s*rank L D ≤ (1+s+s+h)*rank L U := by
  let b := ⌊exp (s*A)⌋₊
  let H := ⌊exp (h*A)⌋₊
  have lb : (b:ℝ) ≤ exp (s*A) := Nat.floor_le (exp_pos _).le
  have pb : exp (s*A) ≤ (b:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have lh : (H:ℝ) ≤ exp (h*A) := Nat.floor_le (exp_pos _).le
  have seen : transfers U D (b*b) := by
    intro a ha
    apply see
    have e : ((∑ i, |a i| : ℤ):ℝ) ≤ (b:ℝ)*b := by exact_mod_cast ha
    have t := e.trans (mul_le_mul lb lb (by positivity) (exp_pos _).le)
    rwa [← exp_add,← two_mul,← mul_assoc] at t
  refine rate pa ps ph lb pb lh (finite U D L seen (fun i => floor (small i)) ?_)
  intro x
  exact floor (by simpa using height x)

end
end V88.ReadRank
