import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-! A horizontal slice of the sum of two pairings has rank at most two,
even after independent rectangular maps on all four sites. -/
namespace V88.Pairing
open Matrix
noncomputable section

variable {Q V : Type} [Fintype Q] [Fintype V] {K : Type} [Field K]

/-- The two horizontal rows and the two vertical maps. The double
sum runs over the two free letters of each pairing. -/
def slice (p q : Q → K) (C D : Matrix V Q K) : Matrix V V K :=
  Matrix.of fun k l =>
    ∑ x, ∑ y, p x * q y * (C k x * D l y + C k y * D l x)

omit [Fintype V] in
theorem split (p q : Q → K) (C D : Matrix V Q K) :
    slice p q C D = vecMulVec (C.mulVec p) (D.mulVec q) +
      vecMulVec (C.mulVec q) (D.mulVec p) := by
  ext i j
  change (∑ x, ∑ y, p x * q y * (C i x * D j y + C i y * D j x)) =
    (∑ x, C i x * p x) * (∑ y, D j y * q y) + (∑ y, C i y * q y) * (∑ x, D j x * p x)
  nth_rw 1 [mul_comm (∑ x, C i x * q x)]
  simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- A rank bound by an explicit factorization over two indices. -/
theorem rank_two (p q : Q → K) (C D : Matrix V Q K) :
    (slice p q C D).rank ≤ 2 := by
  let L : Matrix V (Fin 2) K := Matrix.of fun i => ![C.mulVec p i, C.mulVec q i]
  let R : Matrix (Fin 2) V K := Matrix.of fun j => ![D.mulVec q, D.mulVec p] j
  have fact : slice p q C D = L * R := by
    ext i j
    rw [split,Matrix.mul_apply,Fin.sum_univ_two]
    rfl
  rw [fact]
  exact le_trans (rank_mul_le_left L R) (by simpa using rank_le_card_width L)

variable {A k : Type} [CommRing A] [CommRing k] [Nontrivial k] [DecidableEq V]

/-- No denominators on the legs need to be controlled. Only the
chosen final matrix must descend to the ring A. -/
theorem full_lift_rank (ι : A →+* K) (hι : Function.Injective ι)
    (ρ : A →+* k) (U : Matrix V V A) (h : ρ.mapMatrix U = 1) :
    (ι.mapMatrix U).rank = Fintype.card V := by
  apply rank_of_det_ne_zero
  rw [← ι.map_det]
  intro hz
  have ht := hι (hz.trans (map_zero ι).symm)
  have he := ρ.map_det U
  rw [ht,map_zero,h,det_one] at he
  exact zero_ne_one he

theorem single (ι : A →+* K) (hι : Function.Injective ι)
    (ρ : A →+* k) (U : Matrix V V A) (h : ρ.mapMatrix U = 1)
    (p q : Q → K) (C D : Matrix V Q K) (he : ι.mapMatrix U = slice p q C D) :
    Fintype.card V ≤ 2 := by
  rw [← full_lift_rank ι hι ρ U h,he]
  exact rank_two p q C D

end
end V88.Pairing
