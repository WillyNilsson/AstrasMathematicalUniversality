import V88.Signs

/-!
Repeated signing with an exact final remainder. The output alphabet is
{-1,0,1}. All multipliers and all entries of the reconstruction are integers.
-/

open Real Finset
open Fintype (card)

noncomputable section

namespace V88.Signs

variable {I J : Type} [Fintype I] [Fintype J]

def read (r : I → ℤ) (x : I → ℝ) : ℝ := ∑ i, (r i : ℝ) * x i

def bit (b : Bool) : ℤ := if b then 1 else 0

def update (u s : I → Bool) (i : I) := u i && !(s i)

def digit (u s : I → Bool) (i : I) : ℤ := bit (u i) - 2 * bit (update u s i)

omit [Fintype I] in
theorem digit_mem (u s : I → Bool) (i) :
    digit u s i = -1 ∨ digit u s i = 0 ∨ digit u s i = 1 := by
  unfold digit bit update
  cases u i <;> cases s i <;> simp

theorem bit_bound (u : I → Bool) (x : I → ℝ) :
    |read (bit ∘ u) x| ≤ √(card I) * len x := by
  have sm : ∑ i, (↑(bit (u i)) : ℝ)^2 ≤ card I := by
    refine le_trans (b := ∑ _ : I, (1 : ℝ)) (sum_le_sum fun i _ => ?_) (by simp)
    unfold bit
    cases u i <;> simp
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (sqrt_nonneg _) (len_nonneg _))).mp
  rw [sq_abs, mul_pow, sq_sqrt (Nat.cast_nonneg _), len_sq]
  exact (sum_mul_sq_le_sq_mul_sq univ (fun i => (bit (u i) : ℝ)) x).trans
    (mul_le_mul_of_nonneg_right sm (sum_nonneg fun _ _ => sq_nonneg _))

theorem split (x : J → I → ℝ) {a : ℝ} (pos : 0 < a)
    (many : 2 * card J ≤ exp (a ^ 2 / 2)) (u : I → Bool) :
    ∃ s : I → Bool, ∀ j, |read (digit u s) (x j)| ≤ a * len (x j) := by
  let y (j : J) (i : I) := (bit (u i) : ℝ) * x j i
  obtain ⟨s, good⟩ := simultaneous y pos many
  refine ⟨s, fun j => ?_⟩
  have eq : read (digit u s) (x j) = sum s (y j) := by
    apply sum_congr rfl
    intro i _
    unfold y digit bit update sign
    cases u i <;> cases s i <;> simp
  have le : len (y j) ≤ len (x j) := by
    apply sqrt_le_sqrt
    refine sum_le_sum fun i _ => ?_
    unfold y bit
    cases u i <;> simp [sq_nonneg]
  rw [eq]
  exact (good j).trans (mul_le_mul_of_nonneg_left le pos.le)

theorem half (u s : I → Bool) (x : I → ℝ) :
    2 * read (bit ∘ update u s) x = read (bit ∘ u) x - read (digit u s) x := by
  rw [read, read, read, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, digit, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  ring

def Good (x : J → I → ℝ) (u : I → Bool) (a : ℝ) (L : ℕ)
    (D : Fin (L+1) → I → ℤ) : Prop :=
  (∀ i, bit (u i) = ∑ r, 2 ^ r.val * D r i) ∧
  (∀ r i, D r i = -1 ∨ D r i = 0 ∨ D r i = 1) ∧
  (∀ r j, |read (D r) (x j)| ≤ (1+a) * len (x j))

theorem from_bound (x : J → I → ℝ) {a : ℝ} (pos : 0 < a)
    (many : 2 * card J ≤ exp (a ^ 2 / 2)) (u : I → Bool) (L : ℕ)
    (small : ∀ j, |read (bit ∘ u) (x j)| ≤ (2^L+a) * len (x j)) :
    ∃ D, Good x u a L D := by
  induction L generalizing u with
  | zero =>
    refine ⟨fun _ => bit ∘ u, ?_, ?_, ?_⟩
    · simp
    · intro r i
      unfold bit
      cases u i <;> simp
    · intro r j
      simpa using small j
  | succ L ih =>
    obtain ⟨s, good⟩ := split x pos many u
    have next (j) : |read (bit ∘ update u s) (x j)| ≤ (2^L+a) * len (x j) := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
      rw [← abs_of_pos (show (0:ℝ) < 2 by norm_num), ← abs_mul, half,
          abs_of_pos (show (0:ℝ) < 2 by norm_num)]
      refine (abs_sub _ _).trans ((add_le_add (small j) (good j)).trans ?_)
      rw [pow_succ]
      exact le_of_eq (by ring)
    obtain ⟨D, reconstruction, alphabet, test⟩ := ih (update u s) next
    let T : Fin (L+2) → I → ℤ := Fin.cons (digit u s) D
    refine ⟨T, fun i => ?_, fun r i => ?_, fun r j => ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [T, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero,
        one_mul, pow_succ', mul_assoc, ← mul_sum, ← reconstruction]
      unfold digit
      ring
    · cases r using Fin.cases with
      | zero => simpa [T] using digit_mem u s i
      | succ r => simpa [T] using alphabet r i
    · cases r using Fin.cases with
      | zero =>
        simpa [T] using (good j).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (len_nonneg _))
      | succ r => simpa [T] using test r j

theorem masks (x : J → I → ℝ) {a : ℝ} (pos : 0 < a)
    (many : 2 * card J ≤ exp (a ^ 2 / 2)) (u : I → Bool) (L : ℕ)
    (width : √(card I) ≤ (2:ℝ)^L) :
    ∃ D, Good x u a L D :=
  from_bound x pos many u L fun j => (bit_bound u (x j)).trans
    (mul_le_mul_of_nonneg_right (width.trans (le_add_of_nonneg_right pos.le)) (len_nonneg _))

end V88.Signs
