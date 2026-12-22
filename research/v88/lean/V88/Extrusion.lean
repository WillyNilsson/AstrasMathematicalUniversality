import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Convexity, an upper bound of the right slope and a comparison with
the preceding layer force the exact segment increment. -/

namespace V88.Valued

private theorem squeeze {r b : ℝ} (h : ∀ n : ℕ, 1 ≤ n → (n : ℝ)*r ≤ b) :
    r ≤ 0 := by
  by_contra! hpos
  obtain ⟨n,hn⟩ := exists_nat_gt (b/r)
  have he := h (n+1) (by omega)
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at he
  linarith [(div_lt_iff₀ hpos).mp hn]

theorem extrusion (f : ℝ → ℝ) (c u d : ℝ)
    (conv : ConvexOn ℝ (Set.Ici 0) f)
    (lo : ∀ n : ℕ, 1 ≤ n → c + n*d ≤ f n)
    (hi : ∀ n : ℕ, 1 ≤ n → f n ≤ u + n*d)
    (step : ∀ n : ℕ, f (↑n+1) - f n ≤ f 1 - f 0) :
    f 1 - f 0 = d := by
  have up : f 1 - f 0 - d ≤ 0 := by
    apply squeeze (b := u - f 0)
    intro n hn
    have le : (1:ℝ) ≤ n := by exact_mod_cast hn
    have pos : 0 < (n:ℝ) := by linarith
    have a := conv.2 (show (0:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl)
      (show (n:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr pos.le)
      (show 0 ≤ (1:ℝ) - 1/n from sub_nonneg.mpr ((div_le_iff₀ pos).mpr (by simpa using le)))
      (show 0 ≤ (1:ℝ)/n by positivity) (sub_add_cancel _ _)
    simp only [smul_eq_mul,mul_zero,zero_add,div_mul_cancel₀ _ pos.ne'] at a
    have b := mul_le_mul_of_nonneg_left a pos.le
    have hx : (n:ℝ) * (1/n) = 1 := by field_simp
    rw [mul_add, ← mul_assoc, mul_sub,mul_one,hx,← mul_assoc,hx] at b
    nlinarith [hi n hn]
  have low : d - (f 1 - f 0) ≤ 0 := by
    apply squeeze (b := f 0 - c)
    intro n hn
    have e (k : ℕ) : f k ≤ f 0 + k*(f 1 - f 0) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        linarith [step k]
    linarith [lo n hn,e n]
  linarith

end V88.Valued
