import V88.MassView

/-! Signed tests on two alternating lists. The first map cancels
pair by pair and the second leaves only the two endpoints. -/
namespace V88.View
open Finset
noncomputable section

variable {X Y I : Type*}

def gap (x y : ℕ → X) (n : ℕ) (g : X → ℝ) :=
  ∑ j ∈ range n, (g (x j)-g (y j))

theorem hidden (x y : ℕ → X) (n : ℕ) (f : X → Y)
    (pair : ∀ j < n, f (x j) = f (y j)) (g : Y → ℝ) :
    gap x y n (g ∘ f) = 0 := by
  apply sum_eq_zero
  intro i hi
  simp [pair i (mem_range.mp hi)]

theorem ends (x y : ℕ → X) (n : ℕ) (f : X → Y)
    (pair : ∀ j < n, f (y j) = f (x (j+1))) (g : Y → ℝ) :
    gap x y n (g ∘ f) = g (f (x 0))-g (f (x n)) := by
  apply Eq.trans _ (sum_range_sub' (fun j => g (f (x j))) n)
  apply sum_congr rfl
  intro i hi
  simp [pair i (mem_range.mp hi)]

theorem bounded (x y : ℕ → X) (n : ℕ) (g : X → ℝ) (hg : ∀ z, |g z| ≤ 1) :
    |gap x y n g| ≤ 2*n := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  have he (i : ℕ) (_ : i ∈ range n) : |g (x i)-g (y i)| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [hg (x i),hg (y i)])
  have h := sum_le_card_nsmul (range n) (fun i => |g (x i)-g (y i)|) 2 he
  rw [nsmul_eq_mul,card_range,mul_comm] at h
  exact h

theorem attained (x y : ℕ → X) (n : ℕ)
    (ne : ∀ i < n, ∀ j < n, x i ≠ y j) :
    ∃ g : X → ℝ, (∀ z, |g z| ≤ 1) ∧ gap x y n g = 2*n := by
  classical
  let g : X → ℝ := fun z => if ∃ i < n, x i = z then 1 else -1
  refine ⟨g,by intro z; unfold g; split <;> norm_num,?_⟩
  have he (i : ℕ) (hi : i ∈ range n) : g (x i)-g (y i) = 2 := by
    have a : g (x i) = 1 := ite_eq_left ⟨i,mem_range.mp hi,rfl⟩
    have b : g (y i) = -1 := by
      apply ite_eq_right
      rintro ⟨j,hj,e⟩
      exact ne j hj i (mem_range.mp hi) e
    rw [a,b]
    norm_num
  rw [gap,sum_congr rfl he,sum_const,card_range,nsmul_eq_mul,mul_comm]

theorem obstruction (x y : ℕ → X) (n : ℕ) (f g : X → Y)
    (p : ∀ j < n, f (x j) = f (y j))
    (q : ∀ j < n, g (y j) = g (x (j+1)))
    (T : Finset I) (F : I → X → Y)
    (a b : Y → ℝ) (hb : ∀ t, |b t| ≤ 1)
    (φ : I → Y → ℝ) (hf : ∀ i, ∀ t, |φ i t| ≤ 1) :
    |gap x y n (a ∘ f)| + |gap x y n (b ∘ g)| +
      (∑ i ∈ T, |gap x y n (φ i ∘ F i)|) ≤ 2 + T.card*(2*n) := by
  rw [hidden x y n f p,ends x y n g q,abs_zero,zero_add]
  apply add_le_add
  · exact (abs_sub _ _).trans (by linarith [hb (g (x 0)),hb (g (x n))])
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ (fun i _ => bounded x y n _ (fun z => hf i (F i z)))

end
end V88.View
