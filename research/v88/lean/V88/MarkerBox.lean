import V88.MarkerCount

/-! If each reason for failure excludes at most one point of
each line in its assigned direction, a large enough box works. -/
namespace V88.Marker
noncomputable section

variable {I W : Type*} [Fintype I] [Fintype W] {L : ℕ}

theorem box (dir : W → I) (bad : W → (I → Fin L) → Prop)
    (thin : ∀ w x y, bad w x → bad w y → (∀ i, i ≠ dir w → x i = y i) → x = y)
    (big : Fintype.card W < L) :
    ∃ x, ∀ w, ¬bad w x := by
  classical
  by_contra! h
  choose color mark using h
  let code (x : Fin L × (I → Fin L)) :=
    (color x.2,Function.update x.2 (dir (color x.2)) x.1)
  have one : Function.Injective code := by
    rintro ⟨r,x⟩ ⟨s,y⟩ hxy
    have e : color x = color y := congrArg Prod.fst hxy
    have eq : Function.update x (dir (color x)) r = Function.update y (dir (color y)) s :=
      congrArg Prod.snd hxy
    rw [← e] at eq
    have same : x = y := by
      refine thin (color x) x y (mark x) (by rw [e]; exact mark y) fun i hi => ?_
      simpa only [Function.update_of_ne hi] using congrFun eq i
    have rs : r = s := by simpa only [Function.update_self] using congrFun eq (dir (color x))
    rw [same,rs]
  have bound := Fintype.card_le_of_injective code one
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin] at bound
  have pos : 0 < Fintype.card (I → Fin L) := by
    rw [Fintype.card_fun,Fintype.card_fin]
    exact pow_pos ((Nat.zero_le _).trans_lt big) _
  exact big.not_ge (Nat.le_of_mul_le_mul_right bound pos)

end
end V88.Marker
