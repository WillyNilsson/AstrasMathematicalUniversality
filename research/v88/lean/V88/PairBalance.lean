import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Three complementary pairs of bases, each required at density one
half. The score dual can be evaluated by centering all three pairs. -/

namespace V88.Mark
noncomputable section

def pair (x y b c : ℝ) :=
  max (x+y-b) (-x-y-c)

lemma pair_eq (x y b c : ℝ) :
    pair x y b c = |x + (y-(b-c)/2)| - (b+c)/2 := by
  rw [pair, abs_eq_max_neg, ← max_sub_sub_right]
  congr 1 <;> ring

def score (x y z a b c u v w i j k l : ℝ) :=
  max (pair x ((i+j-k-l)/2) a u)
    (max (pair y ((i+k-j-l)/2) b v) (pair z ((i+l-j-k)/2) c w))

def centered (x y z a b c u v w : ℝ) :=
  max (|x|-(a+u)/2) (max (|y|-(b+v)/2) (|z|-(c+w)/2))

theorem center_exists (a b c u v w : ℝ) :
    ∃ i j k l : ℝ, i+j+k+l = 0 ∧ ∀ x y z,
      score x y z a b c u v w i j k l = centered x y z a b c u v w := by
  let i := ((a-u)+(b-v)+(c-w))/4
  let j := (a-u)/2-i
  let k := (b-v)/2-i
  let l := (c-w)/2-i
  refine ⟨i,j,k,l,by dsimp [l,k,j,i]; ring,?_⟩
  intro x y z
  unfold score centered
  simp only [pair_eq]
  have h : (i+j-k-l)/2-(a-u)/2 = 0 := by dsimp [l,k,j,i]; ring
  have g : (i+k-j-l)/2-(b-v)/2 = 0 := by dsimp [l,k,j,i]; ring
  have f : (i+l-j-k)/2-(c-w)/2 = 0 := by dsimp [l,k,j,i]; ring
  rw [h,g,f,add_zero,add_zero,add_zero]

lemma symmetric (x y a b r s : ℝ) (hr : pair x y a b ≤ r)
    (hs : pair (-x) y a b ≤ s) : |x| - (a+b)/2 ≤ (r+s)/2 := by
  rw [pair,max_le_iff] at hr hs
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    linarith
  rw [abs_of_nonpos h]
  linarith

theorem center_min (x y z a b c u v w i j k l : ℝ) :
    centered x y z a b c u v w ≤
      (score x y z a b c u v w i j k l + score (-x) (-y) (-z) a b c u v w i j k l)/2 := by
  unfold score centered
  refine max_le (symmetric x ((i+j-k-l)/2) a u _ _ (le_max_left ..) (le_max_left ..))
    (max_le ?_ ?_)
  · exact symmetric y ((i+k-j-l)/2) b v _ _ (le_max_of_le_right (le_max_left ..))
      (le_max_of_le_right (le_max_left ..))
  exact symmetric z ((i+l-j-k)/2) c w _ _ (le_max_of_le_right (le_max_right ..))
    (le_max_of_le_right (le_max_right ..))

theorem cut (x a b c u v w : ℝ) (h : 0 ≤ b+v) (g : 0 ≤ c+w)
    (e : b+v = 0 ∨ c+w = 0) :
    centered x 0 0 a b c u v w = max (|x|-(a+u)/2) 0 := by
  unfold centered
  rw [abs_zero]
  congr 1
  apply le_antisymm (max_le (by linarith) (by linarith))
  rcases e with e|e
  · exact le_max_of_le_left (by linarith)
  exact le_max_of_le_right (by linarith)

end
end V88.Mark
