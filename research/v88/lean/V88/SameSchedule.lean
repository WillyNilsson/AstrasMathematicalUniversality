import V88.SameSize

/-! Exact budgets for ordered tests, including their pullback factors. -/
namespace V88.Repeat
open Finset
noncomputable section

def bits (L B i : ℕ) := L * B * (L+1)^i
def sizes {n : ℕ} (L B : ℕ) (i : Fin n) := 2 ^ bits L B i.val

theorem series (L B s : ℕ) :
    2^B * (∏ j ∈ range s, (2:ℕ)^bits L B j) = 2^(B*(L+1)^s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [prod_range_succ,← mul_assoc,ih,← pow_add,pow_succ (L+1)]
    congr 1
    unfold bits
    ring

theorem subtotal {n : ℕ} (L B : ℕ) (i : Fin n) :
    2^B * prior (sizes L B) i = 2^(B*(L+1)^i.val) := by
  rw [← series]
  congr 1
  refine prod_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · intro j h
    have jlt : j < i := mem_Iio.mp h
    exact mem_range.mpr jlt
  · intro a _ b _ eq
    exact Fin.ext eq
  · intro j h
    have e := mem_range.mp h
    exact ⟨⟨j,e.trans i.isLt⟩,mem_Iio.mpr e,rfl⟩
  · exact fun _ _ => rfl

theorem size_top {n : ℕ} (L B : ℕ) (i : Fin n) :
    sizes L B i ≤ 2^bits L B n :=
  Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) i.isLt.le))

end
end V88.Repeat
