import V88.ExactEnergy

/-! Orthogonal projection, including the zero direction. -/
namespace V88.ExactSupport
open Finset
noncomputable section

variable {X I : Type} [Fintype X]

def dot (u v : X → ℝ) := ∑ x, u x * v x

def away (u v : X → ℝ) (x : X) := v x - (dot v u / dot u u) * u x

theorem dot_self (u : X → ℝ) : dot u u = ∑ x, u x ^ 2 := by simp [dot,sq]

theorem dot_symm (u v : X → ℝ) : dot u v = dot v u := by simp [dot,mul_comm]

theorem dot_left (u v w : X → ℝ) :
    dot (away u v) w = dot v w - (dot v u/dot u u) * dot u w := by
  simp only [dot,away,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]

theorem away_symm (u v w : X → ℝ) : dot v (away u w) = dot (away u v) w := by
  rw [dot_symm v,dot_left,dot_left,dot_symm w v,dot_symm w u,dot_symm u v]
  ring

theorem shorter (u v : X → ℝ) : ∑ x, away u v x ^ 2 ≤ ∑ x, v x ^ 2 := by
  rw [← dot_self,← dot_self,dot_left,away_symm,dot_left,
    dot_symm u (away u v),dot_left]
  by_cases h : dot u u = 0
  · simp [h]
  · have hpos : 0 < dot u u :=
      lt_of_le_of_ne (by rw [dot_self]; positivity) (Ne.symm h)
    have he : dot v u / dot u u * dot u u = dot v u := div_mul_cancel₀ _ h
    rw [he,sub_self,mul_zero,sub_zero,dot_symm u v]
    exact sub_le_self _ (by rw [div_mul_eq_mul_div,← sq]; positivity)

theorem remove (u : X → ℝ) (x : X) : away u u x = 0 := by
  unfold away
  by_cases h : dot u u = 0
  · have hx : u x ^ 2 ≤ 0 := by
      rw [← h,dot_self]
      exact Finset.single_le_sum (f := fun i => u i ^ 2) (fun i _ => sq_nonneg _) (mem_univ x)
    have he : u x = 0 := by nlinarith
    simp [he]
  · rw [div_self h,one_mul,sub_self]

theorem deflate {A : X → X → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hu : Energy A a) (u : X → ℝ) : Energy (fun x y => away u (A · y) x) a := by
  intro v
  change (∑ y, dot v (away u (A · y)) ^ 2) ≤ _
  simp_rw [away_symm]
  exact (hu (away u v)).trans (mul_le_mul_of_nonneg_left (shorter u v) ha)

end
end V88.ExactSupport
