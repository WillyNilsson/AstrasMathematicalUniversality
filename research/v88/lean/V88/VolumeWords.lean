import V88.VolumeMod

/-! Integer denominator clearing on a word. Read the shared letter as true. -/
namespace V88.Volume
open Finset Matrix
noncomputable section

abbrev Words (n : ℕ) := Fin n → Bool

variable (κ : ℤ) {n : ℕ}

def factor (i j : Bool) : ℤ := if i ∧ j then κ else 1

def denominator (i : Bool) : ℤ := if i then κ else 1

def right (i j : Bool) : ℤ := if i ∧ ¬j then κ else 1

def left (i j : Bool) : ℤ := if i = j then 1 else -right κ i j

def power (n : ℕ) (f : Bool → Bool → ℤ) : Matrix (Words n) (Words n) ℤ :=
  Matrix.of fun x y => ∏ i, f (x i) (y i)

def row_scale (x : Words n) := ∏ i, denominator κ (x i)

theorem clear (x y : Words n) :
    power n (right κ) x y * power n (factor κ) x y = row_scale κ x := by
  unfold power row_scale
  rw [Matrix.of_apply,Matrix.of_apply,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases x i <;> cases y i <;> simp [right,factor,denominator]

theorem invert (n : ℕ) : power n (left κ) * power n (right κ) =
    ((1-κ)^n) • (1 : Matrix (Words n) (Words n) ℤ) := by
  have one (i j : Bool) : ∑ t : Bool, left κ i t * right κ t j =
      if i = j then 1-κ else 0 := by
    cases i <;> cases j <;> simp [left,right] <;> ring
  ext x y
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  simp only [power,Matrix.of_apply,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i t => left κ (x i) t * right κ t (y i))]
  simp_rw [one]
  by_cases h : x = y
  · subst y
    simp
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (mem_univ i) (ite_eq_right hi),ite_eq_right h,mul_zero]

theorem size_product (f : Bool → Bool → ℤ) (x y : Words n) {C : ℝ}
    (h : ∀ i j, |(f i j : ℝ)| ≤ C) :
    |(power n f x y:ℝ)| ≤ C^n := by
  simp only [power,Matrix.of_apply,Int.cast_prod,Finset.abs_prod]
  simpa using Finset.prod_le_prod₀ (s := univ)
    (fun i _ => abs_nonneg (f (x i) (y i):ℝ)) (fun i _ => h (x i) (y i))

theorem bounds (x y : Words n) {b : ℕ} (h : |(κ:ℝ)| ≤ 2^b) :
    |(power n (right κ) x y:ℝ)| ≤ 2^(b*n) ∧ |(row_scale κ x:ℝ)| ≤ 2^(b*n) := by
  rw [pow_mul]
  have h1 : (1:ℝ) ≤ 2^b := one_le_pow₀ (by norm_num)
  constructor
  · apply size_product
    intro i j
    unfold right
    split <;> simp [h,h1]
  · change |(power n (fun i _ => denominator κ i) x y:ℝ)| ≤ _
    apply size_product
    intro i j
    unfold denominator
    split <;> simp [h,h1]

end
end V88.Volume
