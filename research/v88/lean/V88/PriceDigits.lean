import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

/-! No carries in the four channels. The first three slots are
multiplicities from matrices of rank four, the fourth a fixed block. -/
namespace V88.Padding

def channel (a b c t : ℕ) := a + 5*b + 25*c + 125*t

theorem channel_size {a b c t : ℕ} (p : a ≤ 4) (q : b ≤ 4) (r : c ≤ 4) (s : t ≤ 1) :
    channel a b c t ≤ 249 := by unfold channel; omega

theorem slots {a b c t x y z u : ℕ}
    (p : a ≤ 4) (q : b ≤ 4) (r : c ≤ 4) (p' : x ≤ 4) (q' : y ≤ 4) (r' : z ≤ 4)
    (h : channel a b c t = channel x y z u) :
    a = x ∧ b = y ∧ c = z ∧ t = u := by
  unfold channel at h
  omega

def code (b : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, x => x 0 + code b n (fun i => x (i+1))*b

theorem visible {b n : ℕ} (hb : 0 < b) (x y : ℕ → ℕ)
    (hx : ∀ i, x i < b) (hy : ∀ i, y i < b)
    (h : code b n x = code b n y) : ∀ i < n, x i = y i := by
  induction n generalizing x y with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [code,code] at h
    have e := congrArg (fun z => z % b) h
    simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (hx 0),Nat.mod_eq_of_lt (hy 0)] at e
    rw [e] at h
    have he := Nat.eq_of_mul_eq_mul_right hb (Nat.add_left_cancel h)
    intro i hi
    cases i with
    | zero => exact e
    | succ i =>
      exact ih (fun j => x (j+1)) (fun j => y (j+1))
        (fun j => hx _) (fun j => hy _) he i (by omega)

theorem enough (k : ℕ) (p : 2 ≤ k) : 249 < k^8 := by
  have h : (2:ℕ)^8 ≤ k^8 := Nat.pow_le_pow_left p _
  omega

theorem natural_factor (a b c e f σ : ℕ) (he : e*f = c) (h : a*e = σ*b) :
    a*c = σ*b*f := by rw [← he,← mul_assoc,h]

end V88.Padding
