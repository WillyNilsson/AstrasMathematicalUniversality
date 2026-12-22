import V88.VolumeLabels

/-! Digit packing with an integral leading carry and a bounded tail. -/
namespace V88.Pack
open Finset
noncomputable section

def value (L : ℕ) (u : ℕ → ℤ) : ℕ → ℝ
  | 0 => 0
  | t+1 => u 0 + value L (fun i => u (i+1)) t / 2^L

variable {u : ℕ → ℤ} {L t d : ℕ}

theorem size (hL : 0 < L) (hu : ∀ i, |(u i:ℝ)| ≤ 2^d) (t : ℕ) :
    |value L u t| ≤ (2:ℝ)^(d+1) := by
  induction t generalizing u with
  | zero => simp [value]
  | succ t ih =>
    rw [value]
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^L)]
    have hl : (2:ℝ) ≤ 2^L := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hL
    have hh := ih (u := fun i => u (i+1)) (fun i => hu (i+1))
    have ht := (div_le_div_of_nonneg_right hh (by positivity : 0 ≤ (2:ℝ)^L)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hl)
    exact (add_le_add (hu 0) ht).trans_eq (by rw [pow_succ]; ring)

theorem integer (L : ℕ) (u : ℕ → ℤ) (t : ℕ) :
    ∃ z : ℤ, (2:ℝ)^(L*t)*value L u (t+1) = z := by
  induction t generalizing u with
  | zero => exact ⟨u 0,by simp [value]⟩
  | succ t ih =>
    obtain ⟨z,hz⟩ := ih (fun i => u (i+1))
    refine ⟨2^(L*(t+1))*u 0+z,?_⟩
    rw [value,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,← hz,
      Nat.mul_succ,pow_add]
    field_simp

theorem read (hL : 0 < L) (hu : ∀ i, |(u i:ℝ)| ≤ 2^d) (j : ℕ) (hj : j < t) :
    ∃ (z : ℤ) (e : ℝ), |e| ≤ (2:ℝ)^(d+1)/2^L ∧
      (2:ℝ)^(L*j)*value L u t = 2^L*z + u j + e := by
  induction j generalizing t u with
  | zero =>
    cases t with
    | zero => omega
    | succ t =>
      refine ⟨0,value L (fun i => u (i+1)) t / 2^L,?_,by simp [value]⟩
      rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^L)]
      exact div_le_div_of_nonneg_right (size hL (fun i => hu (i+1)) t) (by positivity)
  | succ j ih =>
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨z,e,hb,he⟩ := ih (u := fun i => u (i+1)) (fun i => hu (i+1)) (t := t) (by omega)
      refine ⟨2^(L*j)*u 0+z,e,hb,?_⟩
      rw [value,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Nat.mul_succ,pow_add]
      have h : (2:ℝ)^(L*j)*2^L*(value L (fun i => u (i+1)) t/2^L) =
          2^L*z + u (j+1) + e := by rw [← he]; field_simp
      rw [mul_add,h]
      ring

end
end V88.Pack
