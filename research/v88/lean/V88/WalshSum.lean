import V88.WalshMove

/-! The sum of the signed corrections is one minus q times the identity. -/
namespace V88.Relabel
open Finset
open scoped Classical
noncomputable section

variable {V F : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
  [Field F] [CharP F 2] [Fintype F]

theorem char_count (F : Type) [Field F] [Fintype F] :
    Fintype.card {φ : AddChar F ℂ // φ ≠ 0} = Fintype.card F - 1 := by
  rw [Fintype.card_subtype_compl (fun φ => φ = 0),Fintype.card_subtype_eq,AddChar.card_eq]

theorem corrections (e : V ≃+ F × F) (w : V ≃ AddChar V ℂ)
    (c : F) (hc : ∀ t : F, t^2+t ≠ c) (x y : V) :
    (∑ φ, (correction e w c φ).eval (fun x y => w x y) x y) =
      1 - if x = y then (Fintype.card F : ℂ) else 0 := by
  let z := quad c (e x+e y)
  have he : z = 0 ↔ x = y := (diagonal c hc (e x) (e y)).trans e.injective.eq_iff
  have ht := Finset.sum_subtype (F := inferInstanceAs (Fintype {φ : AddChar F ℂ // φ ≠ 0})) (p := fun φ : AddChar F ℂ => φ ≠ 0)
    (univ.erase 0) (by simp) (fun φ => φ z)
  simp_rw [correction_eval]
  rw [Finset.sum_neg_distrib]
  change -(∑ φ : {φ : AddChar F ℂ // φ ≠ 0}, φ.val z) = _
  rw [← ht,sum_erase_eq_sub (mem_univ _),AddChar.zero_apply,AddChar.sum_apply_eq_ite,
    if_congr he rfl rfl,neg_sub]

end
end V88.Relabel
