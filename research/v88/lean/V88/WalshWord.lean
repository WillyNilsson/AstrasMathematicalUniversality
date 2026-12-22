import V88.WalshFour

/-! Every word of pairs labels one distinct Walsh row. Independent
binary shears on the pairs supply the large identity matrix. -/
namespace V88.Relabel
open Finset
noncomputable section

abbrev Words (r : ℕ) := Fin r → Pair
variable {r : ℕ}

def walsh (x y : Words r) := ∏ i, four (x i) (y i)

theorem four_zero (x : Pair) : four x 0 = 1 := by simp [four,eps]

theorem four_distinct (x y : Pair) (h : ∀ z, four x z = four y z) : x = y := by
  have he : Function.Injective eps := by
    intro a b hab
    unfold eps at hab
    split_ifs at hab with ha hb hc
    · exact ha.trans hb.symm
    · norm_num at hab
    · norm_num at hab
    · exact (show ∀ x y : Bit, x ≠ 0 → y ≠ 0 → x = y by decide) a b ha hc
  apply Prod.ext
  · simpa [four] using he (h (1,0))
  · simpa [four] using he (h (0,1))

def row (x : Words r) : AddChar (Words r) ℂ :=
  ⟨walsh x, by simp [walsh,four_zero],by
    intro y z
    simp only [walsh,Pi.add_apply,four_add,Finset.prod_mul_distrib]⟩

theorem single (x : Words r) (i : Fin r) (z : Pair) :
    row x (Pi.single i z) = four (x i) z := by
  change walsh x _ = _
  rw [walsh,Finset.prod_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ h
    rw [Pi.single_eq_of_ne h,four_zero]
  · simp

theorem row_injective : Function.Injective (row (r := r)) := by
  intro x y he
  funext i
  apply four_distinct
  intro z
  rw [← single,← single,he]

def table (r : ℕ) : Words r ≃ AddChar (Words r) ℂ :=
  Equiv.ofBijective row ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨row_injective,AddChar.card_eq.symm⟩)

def shears (t : Fin r → Bool) : Term (Words r) where
  row := {
    toFun := fun x i => (step (t i)).row (x i)
    invFun := fun x i => (step (t i)).row.symm (x i)
    left_inv := fun _ => funext (fun _ => Equiv.symm_apply_apply _ _)
    right_inv := fun _ => funext (fun _ => Equiv.apply_symm_apply _ _) }
  left x := ∏ i, (step (t i)).left (x i)
  right x := ∏ i, (step (t i)).right (x i)
  left_sq x := by rw [← Finset.prod_pow]; simp [Term.left_sq]
  right_sq x := by rw [← Finset.prod_pow]; simp [Term.right_sq]

theorem large (x y : Words r) :
    (∑ t, (shears t).eval walsh x y) = if x = y then (2:ℂ)^r else 0 := by
  have he (t : Fin r → Bool) : (shears t).eval walsh x y =
      ∏ i, (step (t i)).eval four (x i) (y i) := by
    simp only [Term.eval,Finset.prod_mul_distrib]
    rfl
  simp_rw [he]
  rw [← Fintype.prod_sum (fun i t => (step t).eval four (x i) (y i))]
  simp_rw [little]
  rw [Fintype.prod_ite_zero]
  simp [← funext_iff]

end
end V88.Relabel
