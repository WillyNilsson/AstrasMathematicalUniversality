import V88.PairNorm
import Mathlib.Tactic.Ring

/-! The two crossed identities on four slices force a squared error.
The coefficient 8 is the determinant of their scalar system up to sign. -/
namespace V88.Pairing
open Matrix
noncomputable section

variable {K Γ I : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [Fintype I] [Nonempty I] (v : Valuation K Γ) {d : Γ}

theorem size_three (A : Matrix I I K) : size v ((3 : K) • A) ≤ size v A := by
  have two : v 2 ≤ 1 := by
    simpa only [one_add_one_eq_two,map_one,max_self] using v.map_add 1 1
  have three : v 3 ≤ 1 := by
    rw [show (3 : K) = 2+1 by ring]
    exact (v.map_add _ _).trans (max_le two (map_one _).le)
  rw [size_scale]
  exact mul_le_of_le_one_left zero_le three

theorem eliminate {A B : Matrix I I K}
    (h : size v (A+(3:K) • B) ≤ d) (g : size v ((3:K) • A+B) ≤ d) :
    v 8 * size v A ≤ d := by
  have he : (8 : K) • A = (3:K) • ((3:K) • A+B) - (A+(3:K) • B) := by
    ext i j
    simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.add_apply,smul_eq_mul]
    ring
  rw [← size_scale,he]
  exact (size_sub v _ _).trans (max_le ((size_three v _).trans g) h)

variable [DecidableEq I]

theorem eight (hd : d < 1) (N L H J U V W Z : Matrix I I K)
    (hn : N ≠ 0)
    (hu : size v (U-1) ≤ d) (hz : size v (Z-1) ≤ d)
    (hv : size v V ≤ d) (hw : size v W ≤ d)
    (a : N * W + (3:K) • (W * L) = H * U)
    (b : (3:K) • (N * W) + W * L = U * J)
    (c : N * Z + (3:K) • (Z * L) = H * V)
    (e : (3:K) • (N * Z) + Z * L = V * J) : v 8 ≤ d^2 := by
  let m := max (size v N) (size v L)
  have hn' := le_max_left (size v N) (size v L)
  have hl' := le_max_right (size v N) (size v L)
  have h1 : size v (N*W) ≤ m*d :=
    (size_mul v N W).trans (mul_le_mul hn' hw zero_le zero_le)
  have h2 : size v (W*L) ≤ m*d := by
    rw [mul_comm m d]
    exact (size_mul v W L).trans (mul_le_mul hw hl' zero_le zero_le)
  have hH : size v H ≤ m*d := by
    refine (right_ok v _ _ hu hd).trans ?_
    rw [← a]
    exact (size_add v _ _).trans (max_le h1 ((size_three v _).trans h2))
  have hJ : size v J ≤ m*d := by
    refine (left_ok v _ _ hu hd).trans ?_
    rw [← b]
    exact (size_add v _ _).trans (max_le ((size_three v _).trans h1) h2)
  have h3 : size v (N * Z + (3:K) • (Z * L)) ≤ d^2*m := by
    rw [c,show d^2*m = m*d*d by rw [sq,mul_comm (d*d),mul_assoc]]
    exact (size_mul v H V).trans (mul_le_mul hH hv zero_le zero_le)
  have h4 : size v ((3:K) • (N * Z) + Z * L) ≤ d^2*m := by
    rw [e,show d^2*m = d*(m*d) by rw [sq,mul_assoc,mul_comm d m]]
    exact (size_mul v V J).trans (mul_le_mul hv hJ zero_le zero_le)
  have h5 := (mul_le_mul_of_nonneg_left (right_ok v N Z hz hd) zero_le).trans
    (eliminate v h3 h4)
  have h6 : v 8 * size v L ≤ d^2*m := by
    refine (mul_le_mul_of_nonneg_left (left_ok v L Z hz hd) zero_le).trans ?_
    exact eliminate v (by rw [add_comm]; exact h4) (by rw [add_comm]; exact h3)
  have hm : 0 < m := (size_pos v hn).trans_le hn'
  apply (mul_le_mul_iff_left₀ hm).mp
  rcases le_total (size v N) (size v L) with h|h
  · exact (mul_le_mul_of_nonneg_left (show m ≤ size v L from max_le h le_rfl) zero_le).trans h6
  · exact (mul_le_mul_of_nonneg_left (show m ≤ size v N from max_le le_rfl h) zero_le).trans h5

end
end V88.Pairing
