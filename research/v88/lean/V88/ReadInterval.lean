import V88.ReadSquare

/-! A rank-one matrix has only one integer coordinate per side.
The interval bound keeps its exact length. -/
namespace V88.ReadRank
open Finset Matrix
noncomputable section

variable {R : Type} [Fintype R]

def mass (a : R → ℤ) := ∑ i, |a i|

theorem diameter (a : R → ℤ) {b : ℕ} (x y : R → Fin (b+1)) :
    a ⬝ᵥ digit x - a ⬝ᵥ digit y ≤ mass a * b := by
  rw [← dotProduct_sub,mass,sum_mul]
  apply sum_le_sum
  intro i _
  exact (le_abs_self _).trans ((abs_mul ..).trans_le
    (mul_le_mul_of_nonneg_left (digit_bound x y i) (abs_nonneg _)))

theorem interval (a : R → ℤ) {b : ℕ}
    (inj : Function.Injective (fun x : R → Fin (b+1) => a ⬝ᵥ digit x)) :
    ((b:ℤ)+1)^Fintype.card R ≤ mass a*b+1 := by
  classical
  let f (x : R → Fin (b+1)) := a ⬝ᵥ digit x
  obtain ⟨y,_,lo⟩ := exists_min_image univ f univ_nonempty
  have inside (x : R → Fin (b+1)) : f x ∈ Icc (f y) (f y + mass a*b) :=
    mem_Icc.mpr ⟨lo x (mem_univ _),by linarith only [show f x-f y ≤ mass a*b from diameter a x y]⟩
  let g (x : R → Fin (b+1)) : Icc (f y) (f y+mass a*b) := ⟨f x,inside x⟩
  have ge : Function.Injective g := fun x y h => inj (congrArg Subtype.val h)
  have e := Fintype.card_le_of_injective g ge
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at e
  have h : 0 ≤ mass a*b := mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  have le : f y ≤ f y+mass a*b+1 := by linarith
  have le' := Int.card_Icc_of_le _ _ le
  have up : ((b:ℤ)+1)^Fintype.card R ≤ (#(Icc (f y) (f y+mass a*b)):ℤ) :=
    by exact_mod_cast e
  linarith

theorem scalar_inj {M : Matrix R R ℤ} {b : ℕ} (a z : R → ℤ)
    (form : ∀ i j, M i j = z i * a j) (one : injects M b) :
    Function.Injective (fun x : R → Fin (b+1) => a ⬝ᵥ digit x) := by
  intro x y he
  apply one
  funext i
  change a ⬝ᵥ digit x = a ⬝ᵥ digit y at he
  simpa only [mulVec,dotProduct,form,mul_assoc,← mul_sum] using
    congrArg (fun z' => z i * z') he

end
end V88.ReadRank
