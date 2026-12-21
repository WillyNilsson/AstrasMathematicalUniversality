import V88.Concave

/-! The two distance scales and the infinite family of price inequalities.
Only movement, the ordinary matrix cut and the finite block estimates are
inputs. All limits are taken separately at each fixed operator degree. -/

open Real Filter Set Topology

noncomputable section

namespace V88.Fusion

def extra (n : ℕ) : ℝ := √(((n:ℝ)+1)^2+1)-((n:ℝ)+1)

theorem extra_le (n : ℕ) : extra n ≤ 1 / ((n:ℝ)+1) := by
  let r := (n:ℝ)+1
  have hr : 0 < r := by unfold r; positivity
  change √(r^2+1)-r ≤ 1/r
  apply sub_le_iff_le_add.mpr
  rw [Real.sqrt_le_left (by positivity)]
  have he : r * (1/r) = 1 := mul_one_div_cancel hr.ne'
  nlinarith [sq_nonneg (1/r)]

theorem extra_zero : Tendsto extra atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat ?_ extra_le
  intro n
  exact sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by linarith))

/-- f m n is the price at vertical radius n+1 with the vertical wire
cost subtracted. L is the base-two logarithm of the horizontal dimension. -/
theorem gain {f : ℕ → ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (base : ∀ n, f 0 n = 2*L) (move : ∀ m, Antitone (f m))
    (cut : ∀ m n, -(2*L)*extra n ≤ f m n)
    (blocks : ∀ m : ℕ, ∃ C : ℝ, ∀ n,
      ((m:ℝ)+1)*f m n + ((m:ℝ)+3)*f (m+2) n ≤
        2*((m:ℝ)+2)*f (m+1) n + C*extra n)
    (n : ℕ) : L ≤ f 1 n := by
  let e (m : ℕ) := ⨅ k, f m k
  have lower (m : ℕ) : BddBelow (range (f m)) := by
    refine ⟨-(2*L), ?_⟩
    rintro _ ⟨k,rfl⟩
    have hu : extra k ≤ 1 :=
      (extra_le k).trans (div_le_one_of_le₀ (by simp) (by positivity))
    nlinarith [cut m k]
  have ltend (m : ℕ) : Tendsto (f m) atTop (𝓝 (e m)) :=
    tendsto_atTop_ciInf (move m) (lower m)
  have he (m : ℕ) : 0 ≤ e m := by
    have h := le_of_tendsto_of_tendsto' (extra_zero.const_mul (-(2*L))) (ltend m) (cut m)
    simpa using h
  have hz : e 0 = 2*L :=
    tendsto_nhds_unique (ltend 0) (by simp only [show f 0 = fun _ => 2*L from funext base]
                                      exact tendsto_const_nhds)
  have hr : rule e := by
    intro m
    obtain ⟨C,hC⟩ := blocks m
    have h := le_of_tendsto_of_tendsto'
      (((ltend m).const_mul ((m:ℝ)+1)).add ((ltend (m+2)).const_mul ((m:ℝ)+3)))
      (((ltend (m+1)).const_mul (2*((m:ℝ)+2))).add (extra_zero.const_mul C)) hC
    simpa using h
  have h := total_rises he hr (Nat.zero_le 1)
  simp only [total, Nat.cast_zero, Nat.cast_one, hz] at h
  exact le_trans (show L ≤ e 1 by linarith) (ciInf_le (lower 1) n)

end V88.Fusion
