import V88.UnitRows

/-! A coordinate obstruction to obtaining a unit row at the original radius. -/
namespace V88.UnitRow

theorem long_coordinate {A B j k : ℤ} (ha : 3 ≤ A) (hb : 1 ≤ B)
    (read : 1 + A*j + (A*B+2)*k = 0) : B*(A-1) ≤ 2*|j| := by
  have ha0 : 0 < A := by omega
  have hb0 : 0 < B := by omega
  have eq : A*(j+B*k) = -(1+2*k) := by linarith
  have lo : A ≤ |1+2*k| := by
    have pos : 1 ≤ |j+B*k| := by
      have nz : j+B*k ≠ 0 := by
        intro e
        rw [e,mul_zero] at eq
        omega
      have h := abs_pos.mpr nz
      omega
    have h := mul_le_mul_of_nonneg_left pos ha0.le
    rw [← abs_neg,← eq,abs_mul,abs_of_pos ha0]
    simpa using h
  have two : A-1 ≤ 2*|k| := by
    have h : |1+2*k| ≤ 1 + 2*|k| := by simpa [abs_mul] using abs_add_le 1 (2*k)
    omega
  have nz : 1 ≤ |k| := by omega
  have comp : B*|k| ≤ |j| := by
    have h : (A*B+2)*|k| ≤ 1 + A*|j| := by
      rw [← abs_of_pos (show 0 < A*B+2 by positivity), ← abs_mul,
        show (A*B+2)*k = -(1+A*j) by linarith,abs_neg]
      simpa [abs_mul,abs_of_pos ha0] using abs_add_le 1 (A*j)
    apply (mul_le_mul_iff_right₀ ha0).mp
    linarith
  linarith [mul_le_mul_of_nonneg_left two hb0.le]

end V88.UnitRow
