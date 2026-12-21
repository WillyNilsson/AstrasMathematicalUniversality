import Mathlib.Data.Nat.Choose.Lucas

/-! Two polynomial coefficients select the support and the first carry
beyond it, for every prime and every number of lower digits. -/
namespace V88.Carry
variable {p : ℕ} [hp : Fact p.Prime]

private theorem split (m t r : ℕ) (h : r < p) :
    ((p*m+r).choose (p*t+(p-1)) : ZMod p) =
      ((r.choose (p-1) : ℕ) : ZMod p) * m.choose t := by
  have a : 0 < p := hp.out.pos
  have b : p-1 < p := by omega
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  apply Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h, Nat.mul_add_mod, Nat.mod_eq_of_lt b,
    Nat.mul_add_div a, Nat.div_eq_of_lt h, Nat.mul_add_div a, Nat.div_eq_of_lt b,
    add_zero, add_zero]

theorem selected (s t n : ℕ) :
    ((n + (p^s-1)).choose (p^s*t+(p^s-1)) : ZMod p) =
      if p^s ∣ n then ((n/p^s).choose t : ZMod p) else 0 := by
  have a : 0 < p := hp.out.pos
  induction s generalizing n with
  | zero => simp
  | succ s ih =>
    have hpow : 0 < p ^ s := by positivity
    have low : p*p^s-1 = p*(p^s-1)+(p-1) := by
      rw [Nat.mul_sub_one]
      have h := Nat.mul_le_mul_left p hpow
      rw [Nat.mul_one] at h
      omega
    rw [pow_succ']
    have tk : p*p^s*t+(p*p^s-1) = p*(p^s*t+(p^s-1))+(p-1) := by
      rw [low]
      ring
    rw [tk]
    by_cases h : p ∣ n
    · obtain ⟨m,rfl⟩ := h
      rw [low, ← add_assoc, ← mul_add, split _ _ _ (by omega), Nat.choose_self, Nat.cast_one,
        one_mul, Nat.mul_div_mul_left _ _ a]
      simpa only [Nat.mul_dvd_mul_iff_left a] using ih m
    have nd : ¬ p*p^s ∣ n := fun w => h (dvd_of_mul_right_dvd w)
    have nz : 0 < n % p := Nat.pos_of_ne_zero (mt (Nat.dvd_of_mod_eq_zero) h)
    have le := Nat.mod_lt n a
    have en : n + (p*p^s-1) = p*(n/p+p^s)+(n%p-1) := by
      rw [mul_add]
      have e := Nat.mod_add_div n p
      have u : 0 < p*p^s := Nat.mul_pos a hpow
      omega
    rw [en, split _ _ _ (by omega), Nat.choose_eq_zero_of_lt (by omega : n%p-1 < p-1),
      Nat.cast_zero,zero_mul,ite_eq_right nd]

end V88.Carry
