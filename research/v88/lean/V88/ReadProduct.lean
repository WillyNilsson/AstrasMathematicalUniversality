import V88.ReadInterval

/-! The two-sided estimate for an outer product of integral vectors.
Neither factor alone gives the exponent on the left. -/
namespace V88.ReadRank
open Finset Matrix
noncomputable section

variable {R : Type} [Fintype R]

theorem single [Nonempty R] {b : ℕ} (a : R → ℤ)
    (inj : Function.Injective (fun x : R → Fin (b+1) => a ⬝ᵥ digit x)) (pb : 0 < b) :
    ((b:ℤ)+1)^(Fintype.card R-1) ≤ mass a := by
  have e := interval a inj
  have p := Fintype.card_pos (α := R)
  have f : (b:ℤ)+1 ≤ mass a*b+1 :=
    (pow_le_pow_right₀ (by simp : (1:ℤ) ≤ b+1) (show 1 ≤ Fintype.card R from p)
      |>.trans e) |>.trans' (by simp)
  have q : (0:ℤ) < b := by exact_mod_cast pb
  have one : 1 ≤ mass a := (mul_le_mul_iff_left₀ q).mp (by linarith)
  apply (mul_le_mul_iff_left₀ (show (0:ℤ) < b+1 by omega)).mp
  rw [← pow_succ,Nat.sub_add_cancel p]
  linarith

theorem product [Nonempty R] {b : ℕ} (pb : 0 < b) (M : Matrix R R ℤ)
    (a z : R → ℤ) (form : ∀ i j, M i j = z i * a j)
    (one : injects M b) (two : injects Mᵀ b) :
    ((b:ℤ)+1)^(2*(Fintype.card R-1)) ≤ ∑ i, ∑ j, |M i j| := by
  have l := single a (scalar_inj a z form one) pb
  have r := single z (scalar_inj (M := Mᵀ) z a
    (fun i j => by rw [transpose_apply,form,mul_comm]) two) pb
  have pa : 0 ≤ mass a := sum_nonneg fun _ _ => abs_nonneg _
  rw [two_mul,pow_add]
  refine (mul_le_mul r l (by positivity) ?_).trans_eq ?_
  · exact sum_nonneg fun _ _ => abs_nonneg _
  · simp only [mass,sum_mul_sum,form,abs_mul]

end
end V88.ReadRank
