import V88.AscentRat

/-! Several integral readings can be stored in one integral array.
Only the values of the specified short forms need to fit in each digit. -/
namespace V88.Ascent
open Finset
noncomputable section

theorem digits_zero {b : ℤ} (pos : 0 < b) (n : ℕ)
    (a : Fin n → ℤ) (small : ∀ i, |a i| < b)
    (zero : (∑ i, b^i.val * a i) = 0) : ∀ i, a i = 0 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [Fin.sum_univ_succ] at zero
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc, ← mul_sum] at zero
    let l := ∑ i : Fin n, b ^ i.val * a i.succ
    have low : b ∣ a 0 := ⟨-l,by rw [mul_neg]; unfold l; linarith⟩
    have first : a 0 = 0 := by
      by_contra z
      exact (small 0).not_ge (Int.le_of_dvd (abs_pos.mpr z) (by rcases abs_choice (a 0) with h|h <;> simp [h, low]))
    rw [first,zero_add] at zero
    have rest := ih (fun i => a i.succ) (fun i => small i.succ)
      ((mul_eq_zero.mp zero).resolve_left pos.ne')
    exact Fin.cases first rest

variable {X : Type} {n : ℕ}

def store (b : ℤ) (u : Fin n → X → ℤ) (x : X) := ∑ i, b^i.val * u i x

variable [Fintype X]

theorem stored (b : ℤ) (u : Fin n → X → ℤ) (h : X → ℤ) :
    h ⬝ᵥ store b u = ∑ i, b^i.val * (h ⬝ᵥ u i) := by
  simp only [store,dotProduct,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm ..

theorem decode {b : ℤ} (pos : 0 < b) (u : Fin n → X → ℤ)
    (h : X → ℤ) (small : ∀ i, |h ⬝ᵥ u i| < b)
    (zero : h ⬝ᵥ store b u = 0) : ∀ i, h ⬝ᵥ u i = 0 := by
  rw [stored] at zero
  exact digits_zero pos n _ small zero

theorem odd_or_list {b : ℤ} (pos : 0 < b) (u : Fin n → X → ℤ) (D : X → ℤ)
    {R ε : ℝ} (pr : 0 < R) (gap : (Fintype.card X : ℝ)^3/R < ε)
    (fits : ∀ h : X → ℤ, (∀ x, |(h x:ℝ)| ≤ R) → ∀ i, |h ⬝ᵥ u i| < b) :
    (∃ h : X → ℤ, (∀ i, |(h i : ℝ)| ≤ R) ∧ (∀ i, h ⬝ᵥ u i = 0) ∧ ¬ 2 ∣ h ⬝ᵥ D) ∨
    (∃ (c : ℚ) (z : X → ℤ), 0 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 1 ∧
      ∀ i, |(D i:ℝ)/2 - ((c:ℝ)*store b u i+z i)| < ε) := by
  rcases odd_or_half (store b u) D pr gap with ⟨h,hh,kill,odd⟩|alt
  · exact Or.inl ⟨h,hh,decode pos u h (fits h hh) kill,odd⟩
  · exact Or.inr alt

end
end V88.Ascent
