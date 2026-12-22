import V88.WalshUpper

/-! Walsh orthogonality and the sum of all target entries of one
arbitrarily signed, scaled and relabelled summand. -/
namespace V88.Relabel
open Finset
noncomputable section

variable {r : ℕ}

def realW (x y : Words r) := (walsh x y).re

theorem signW (x y : Words r) : walsh x y = 1 ∨ walsh x y = -1 := by
  apply sq_eq_one_iff.mp
  rw [walsh,← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i _
  unfold four eps
  split <;> simp

theorem as_real (x y : Words r) : (realW x y : ℂ) = walsh x y := by
  rcases signW x y with h|h <;> simp [realW,h]

theorem orthogonal (p : Equiv.Perm (Words r)) (y z : Words r) :
    (∑ x, realW (p x) y * realW (p x) z) =
      if y = z then (Fintype.card (Words r) : ℝ) else 0 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,as_real,apply_ite Complex.ofReal,
    Complex.ofReal_natCast,Complex.ofReal_zero]
  let e := p.trans (table r)
  change (∑ x, e x y * e x z) = _
  simp_rw [← AddChar.map_add_eq_mul]
  rw [Equiv.sum_comp e (fun φ => φ (y+z)),AddChar.sum_apply_eq_ite]
  have he : y+z = 0 ↔ y = z := by
    have hz : z+z = 0 := by
      funext i
      exact Prod.ext (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _)
    rw [← hz,add_right_cancel_iff]
  exact if_congr he rfl rfl

theorem energy (p q : Equiv.Perm (Words r)) (b : Words r → ℝ) :
    (∑ x, (∑ y, realW (p x) (q y) * b y)^2) =
      Fintype.card (Words r) * (∑ y, (b y)^2) := by
  simp only [sq,Finset.sum_mul_sum]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]
  have he (z : Words r) :
      (∑ x, realW (p x) (q y) * b y * (realW (p x) (q z) * b z)) =
        (if q y = q z then (Fintype.card (Words r) : ℝ) else 0) * (b y*b z) := by
    rw [← orthogonal p,Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp_rw [he]
  simp [ite_mul]

theorem mass_sq (p q : Equiv.Perm (Words r)) (a b : Words r → ℝ) :
    (∑ x, ∑ y, a x * realW (p x) (q y) * b y)^2 ≤
      (∑ x, a x ^ 2) * (Fintype.card (Words r) * (∑ y, b y ^ 2)) := by
  rw [← energy p q b]
  simp only [mul_assoc,← Finset.mul_sum]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

end
end V88.Relabel
