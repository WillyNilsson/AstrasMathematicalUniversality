import V88.AscentRow

/-! The new factor only pays for previously chosen factors, allowing
arbitrary dependence of coefficient heights on requested precision. -/
namespace V88.Ascent
open Finset
noncomputable section

variable {X I R : Type} [Fintype X] [Fintype I] [DecidableEq I] [NormedCommRing R] [NormOneClass R]

theorem replace_leg {B M S : ℝ} (hb : 0 ≤ B) (hm : 1 ≤ M)
    {f g : I → X → R} {D : X → R} (i : I)
    (same : ∀ j, j ≠ i → f j = g j) (hf : ∀ j, ∀ x, ‖f j x‖ ≤ M)
    (hs : Fintype.card (I → X) * (B * M^(Fintype.card I)) ≤ S)
    (kill : sees S (g i) (f i))
    (old : sees B (tensor f) (tensor (fun _ : I => D))) :
    sees B (tensor g) (tensor (fun _ : I => D)) := by
  classical
  intro h hh zero
  apply old h hh
  have he := kill (pull i h f) (fun x =>
    (pulled_bound i hb hm hh (fun j _ => hf j) x).trans hs)
  rw [contraction i h f g same,contraction i h f f (fun _ _ => rfl)] at he
  exact he zero

theorem budget {n : ℕ} {B M Q : ℝ} (hb : 0 ≤ B) (hm : 1 ≤ M)
    (size : (Fintype.card X : ℝ) ≤ Q^n) :
    (Fintype.card (I → X) : ℝ) * (B^n * (M^n)^(Fintype.card I)) ≤
      (Q^(Fintype.card I)*(B*M^(Fintype.card I)))^n := by
  rw [Fintype.card_fun, Nat.cast_pow, mul_pow, mul_pow,
    ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm (Fintype.card I) n,
    pow_mul, pow_mul]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) size _) (by
      have : 0 < M := by linarith
      positivity)

end
end V88.Ascent
