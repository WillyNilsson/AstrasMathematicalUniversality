import V88.BinaryForms
import Mathlib.Tactic.Linarith

/-! The polynomial identities restrict to exactly the required finite formats. -/

noncomputable section

open Polynomial

namespace V88.Fusion

theorem diff_coeff {m : ℕ} {g : Form} (hg : small m g) (i : Bool)
    (n : ℕ) (hn : m ≤ n) : (diff m i g).coeff n = 0 := by
  cases i with
  | true =>
    simp [diff, coeff_derivative, hg (n+1) (Nat.lt_succ_of_le hn)]
  | false =>
    cases n with
    | zero =>
      have : m = 0 := Nat.eq_zero_of_le_zero hn
      simp [diff, this]
    | succ n =>
      simp only [diff, Bool.false_eq_true, ite_false, coeff_sub, coeff_C_mul, coeff_X_mul,
        coeff_derivative]
      rcases hn.eq_or_lt with h|h
      · rw [h, Nat.cast_add, Nat.cast_one]
        ring
      · simp [hg _ h]

theorem entry_small {m : ℕ} {g : Form} (hg : small m g) (u : ℚ) (i j : Bool) :
    small m (entry m u i j g) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hn))
  have a : ((if i = j then C u * g else (0 : Form))).coeff (k+1) = 0 := by
    split <;> simp [coeff_C_mul, hg _ hn]
  unfold entry
  rw [coeff_add, a, zero_add]
  cases j with
  | false => simpa only [Bool.false_eq_true, ite_false, one_mul] using diff_coeff hg i _ hn.le
  | true =>
    change (X * diff (m : ℚ) i g).coeff (k+1) = 0
    rw [coeff_X_mul]
    exact diff_coeff hg i k (Nat.le_of_lt_succ hn)

theorem grad_small {m : ℕ} {g : Form} (hg : small (m+1) g) (k : Bool) :
    small m (grad m g k) := by
  intro n hn
  unfold grad
  rw [← Nat.cast_one (R := ℚ), ← Nat.cast_add]
  exact diff_coeff hg k _ hn

theorem curl_small {m : ℕ} {f : Pair} (hf : ∀ i, small (m+1) (f i)) :
    small m (curl ((m+1:ℕ):ℚ) f) := by
  intro n hn
  rw [curl, coeff_sub, diff_coeff (hf true) false n hn, diff_coeff (hf false) true n hn,
    sub_zero]

theorem join_small {m : ℕ} {f : Pair} (hf : ∀ i, small m (f i)) :
    small (m+1) (join f) := by
  rintro (_|n) hn
  · exact False.elim (Nat.not_lt_zero _ hn)
  rw [join, coeff_add, coeff_X_mul, hf false _ (Nat.lt_of_succ_lt hn),
    hf true _ (Nat.lt_of_succ_lt_succ hn), add_zero]

theorem skew_small {m : ℕ} {g : Form} (hg : small m g) (k : Bool) :
    small (m+1) (skew g k) := by
  rintro (_|n) hn
  · exact False.elim (Nat.not_lt_zero _ hn)
  cases k
  · simp [skew, coeff_X_mul, hg n (Nat.lt_of_succ_lt_succ hn)]
  · exact hg _ (Nat.lt_of_succ_lt hn)

theorem slice_coeff (m n : ℕ) (u : ℚ) (g : Form) :
    (entry m u true true g).coeff n = (u+n) * g.coeff n := by
  cases n
  · simp [entry, diff]
  · simp [entry, diff, coeff_C_mul, coeff_X_mul, coeff_derivative]
    ring

end V88.Fusion
