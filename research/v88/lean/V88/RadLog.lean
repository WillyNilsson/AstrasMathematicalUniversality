import V88.MarkedEstimate

/-! Logarithmic radical and height on positive integers. -/
namespace V88.SixPoint
open Real UniqueFactorizationMonoid
noncomputable section

def ht (z : ℕ) := log (z:ℝ)
def rad (z : ℕ) := ht (radical z)

theorem ht_mul {n m : ℕ} (a : 0 < n) (b : 0 < m) :
    ht (n*m) = ht n + ht m := by
  unfold ht
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]

theorem ht_pow (n k : ℕ) :
    ht (n^k) = k * ht n := by
  unfold ht
  rw [Nat.cast_pow,log_pow]

theorem ht_nonneg {n : ℕ} (a : 0 < n) : 0 ≤ ht n :=
  log_nonneg (by exact_mod_cast a)

theorem ht_mono {n m : ℕ} (a : 0 < n) (b : n ≤ m) : ht n ≤ ht m :=
  log_le_log (by positivity) (by exact_mod_cast b)

theorem rad_le {n : ℕ} (a : 0 < n) : rad n ≤ ht n :=
  ht_mono (Nat.radical_pos n) (Nat.le_of_dvd a radical_dvd_self)

theorem rad_mono {n m : ℕ} (h : n ∣ m) (b : 0 < m) : rad n ≤ rad m :=
  ht_mono (Nat.radical_pos n)
    (Nat.le_of_dvd (Nat.radical_pos m) (radical_dvd_radical h b.ne'))

theorem rad_pow (a : ℕ) {n : ℕ} (hn : 0 < n) : rad (a^n) = rad a := by
  rw [rad,radical_pow a hn.ne',rad]

theorem rad_mul (a b : ℕ) : rad (a*b) ≤ rad a + rad b := by
  unfold rad
  rw [← ht_mul (Nat.radical_pos _) (Nat.radical_pos _)]
  exact ht_mono (Nat.radical_pos _) (Nat.le_of_dvd
    (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _)) radical_mul_dvd)

theorem rad_nonneg (a : ℕ) : 0 ≤ rad a :=
  ht_nonneg (Nat.radical_pos a)

theorem rad_abc {a b : ℕ} (co : Nat.Coprime a b) :
    rad (a*b*(a+b)) = rad a + rad b + rad (a+b) := by
  unfold rad
  rw [Mark.mark_product co rfl,ht_mul (Nat.mul_pos (Nat.radical_pos _)
    (Nat.radical_pos _)) (Nat.radical_pos _),ht_mul (Nat.radical_pos _) (Nat.radical_pos _)]

end
end V88.SixPoint
