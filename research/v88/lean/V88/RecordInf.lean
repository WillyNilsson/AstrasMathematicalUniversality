import V88.RecordTest
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed

/-! The infimum test and quantitative error. This uses the prescribed
geometric progression at all places over the selected rational primes. -/

namespace V88.Records

open Filter Topology Real

theorem error_limit (B C q : ℝ) (hb : 0 < B) (hq : 0 < q) :
    Tendsto (fun n : ℕ => (n+1:ℝ)*B*exp ((C-q*(n+1:ℝ))/B)) atTop (𝓝 0) := by
  have hr : exp (-q/B) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hb)
  have he := tendsto_pow_const_mul_const_pow_of_lt_one 1 (exp_pos _).le hr
  have hs : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => Nat.le_succ n) tendsto_id
  have h := (he.comp hs).const_mul (B * exp (C/B))
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [pow_one, ← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one,
      show (C-q*((n:ℝ)+1))/B = C/B+((n:ℝ)+1)*(-q/B) by ring, Real.exp_add]
  ring

variable (A O e : ℕ → ℝ) (d : ℝ)
  (eq : ∀ n : ℕ, O n + (n+1:ℝ)*d = A n + e n)
  (nonneg : ∀ n, 0 ≤ e n) (small : Tendsto e atTop (𝓝 0)) (mono : Antitone A)

include eq small

theorem slope {a : ℝ} (lim : Tendsto A atTop (𝓝 a)) :
    Tendsto (fun m : ℕ => O m / (m+1:ℝ)) atTop (𝓝 (-d)) := by
  have hu : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := Nat.cast) (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have hh := ((recover A O e d eq small lim).div_atTop hu).sub_const d
  rw [zero_sub] at hh
  refine hh.congr' (Eventually.of_forall fun m => ?_)
  simp only [add_div, mul_div_cancel_left₀ _ (show (m:ℝ)+1 ≠ 0 by positivity), add_sub_cancel_right]

include nonneg mono

theorem formula :
    (∀ n, 0 ≤ A n) ↔ IsGLB (Set.range fun m : ℕ => O m / (m+1:ℝ)) (-d) := by
  have lb : (∀ n, 0 ≤ A n) ↔
      -d ∈ lowerBounds (Set.range fun m : ℕ => O m / (m+1:ℝ)) := by
    rw [lower_test A O e d eq nonneg small mono 0]
    constructor
    · rintro h _ ⟨m,rfl⟩
      rw [le_div_iff₀ (by positivity : 0 < (m:ℝ)+1)]
      linarith [h m]
    intro h m
    have hh := h (Set.mem_range_self m)
    rw [le_div_iff₀ (by positivity : 0 < (m:ℝ)+1)] at hh
    linarith
  constructor
  · intro hn
    refine ⟨lb.mp hn,?_⟩
    have bd : BddBelow (Set.range A) := ⟨0, by rintro _ ⟨i,rfl⟩; exact hn i⟩
    intro b hb
    apply ge_of_tendsto (slope A O e d eq small (tendsto_atTop_ciInf mono bd))
    exact Eventually.of_forall fun m => hb (Set.mem_range_self m)
  exact fun h => lb.mpr h.1

end V88.Records
