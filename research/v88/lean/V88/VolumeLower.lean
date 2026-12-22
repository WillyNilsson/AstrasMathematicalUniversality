import V88.VolumeMixed

/-! A rank bound when an integral nonsingular matrix admits a real error.
Each row can have its own budget. -/
namespace V88.Volume
open Finset Matrix
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

theorem det_bound (A E : Matrix X X ℝ) (e : X → ℝ)
    (Q : ℝ) (he : ∀ i, 0 ≤ e i) (hQ : 1 ≤ Q)
    (hA : ∀ i j, |A i j| ≤ e i * Q) (hE : ∀ i j, |E i j| ≤ e i) :
    |(A+E).det| ≤ (2*Real.sqrt (Fintype.card X)) ^ Fintype.card X *
      (∏ i, e i)*Q^A.rank := by
  rw [split_det]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (s := univ) (fun s _ => mixed_bound A E s e Q he hQ hA hE)).trans
  rw [Finset.sum_const,nsmul_eq_mul,card_univ,Fintype.card_finset,Nat.cast_pow,
    Nat.cast_ofNat,mul_pow]
  exact le_of_eq (by ring)

theorem volume (A E : Matrix X X ℝ) (e : X → ℝ) (Q : ℝ)
    (he : ∀ i, 0 ≤ e i) (hQ : 1 ≤ Q)
    (hA : ∀ i j, |A i j| ≤ e i * Q) (hE : ∀ i j, |E i j| ≤ e i)
    (Z : Matrix X X ℤ) (hZ : Z.det ≠ 0)
    (hz : ∀ i j, (Z i j : ℝ) = A i j+E i j) :
    1 ≤ (2*Real.sqrt (Fintype.card X)) ^ Fintype.card X *
      (∏ i, e i)*Q^A.rank := by
  have hh : (Int.castRingHom ℝ).mapMatrix Z = A+E := by
    ext i j
    exact hz i j
  have hd : (Z.det:ℝ) = (A+E).det := by
    change (Int.castRingHom ℝ) Z.det = _
    rw [RingHom.map_det,hh]
  apply le_trans _ (det_bound _ _ _ _ he hQ hA hE)
  rw [← hd]
  exact Short.integer_lo _ hZ

theorem cost (A E : Matrix X X ℝ) (d h k l : ℕ)
    (hD : Fintype.card X = 2^d)
    (hA : ∀ i j, |A i j| ≤ (2:ℝ)^h * 2^l)
    (hE : ∀ i j, |E i j| ≤ (2:ℝ)^h / 2^k)
    (Z : Matrix X X ℤ) (hZ : Z.det ≠ 0)
    (hz : ∀ i j, (Z i j : ℝ) = A i j+E i j) :
    2*k*2^d ≤ (2+d+2*h)*2^d + 2*(k+l)*A.rank := by
  have hq : (1:ℝ) ≤ 2^(k+l) := one_le_pow₀ (by norm_num)
  have hh := volume A E (fun _ => 2^h/2^k) (2^(k+l)) (fun _ => by positivity) hq
    (fun i j => (hA i j).trans_eq (by rw [pow_add]; field_simp)) hE Z hZ hz
  rw [Finset.prod_const,Finset.card_univ,hD,Nat.cast_pow,Nat.cast_ofNat] at hh
  have hs := pow_le_pow_left₀ (by norm_num) hh 2
  rw [one_pow,mul_pow,mul_pow,← pow_mul (2*_),mul_comm _ 2,pow_mul,mul_pow,
    Real.sq_sqrt (by positivity),← pow_mul (_ / _),div_pow,← pow_mul] at hs
  apply (pow_le_pow_iff_right₀ (show (1:ℝ) < 2 by norm_num)).mp
  rw [← mul_div_assoc,div_mul_eq_mul_div,one_le_div (by positivity)] at hs
  rw [show 2*k*2^d = k*(2^d*2) by ring,pow_mul]
  apply hs.trans_eq
  rw [← pow_add,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]
  congr 1
  ring

end
end V88.Volume
