import V88.ExactColumn

/-! No assumption of exact doubly stochastic scalability. The diagonal
bounds the infimum below and one-column updates force near balancing. -/
namespace V88.ExactSupport
open Finset
noncomputable section

variable {X : Type} [Fintype X] {F : X → X → ℝ}

theorem balance (hF : ∀ i j, 0 ≤ F i j) (hd : ∀ i, 0 < F i i)
    {q : ℝ} (hq : 1 < q) :
    ∃ v : X → ℝ, (∀ i, 0 < v i) ∧ ∀ j, ∑ i, entry F v i j ≤ q := by
  classical
  let d := (q-1)/(2*q)
  let a := (1-d)*(1+d*q)
  have hq' : 0 < q := by linarith
  have hd0 : 0 < d := div_pos (by linarith) (by positivity)
  have hd1 : d < 1 := (div_lt_iff₀ (by positivity : 0 < 2*q)).mpr (by linarith)
  have ha : 1 < a := by
    have hh : a = 1 + d*((q-1)/2) := by
      unfold a d
      field_simp
      ring
    rw [hh]
    exact lt_add_of_pos_right _ (mul_pos hd0 (by linarith))
  let C := {r : ℝ | ∃ v : X → ℝ, (∀ i, 0 < v i) ∧ r = cost F v}
  have hc : C.Nonempty := ⟨_,fun _ => 1,fun _ => one_pos,rfl⟩
  have hl (x : ℝ) (hx : x ∈ C) : ∏ i, F i i ≤ x := by
    obtain ⟨v,hv,rfl⟩ := hx
    exact lower hF hd hv
  have hp := lt_of_lt_of_le (Finset.prod_pos fun i _ => hd i) (le_csInf hc hl)
  obtain ⟨x,⟨v,hv,rfl⟩,hx⟩ := exists_lt_of_csInf_lt hc
    (lt_mul_of_one_lt_right hp ha)
  refine ⟨v,hv,fun j => ?_⟩
  by_contra! h
  have h1 : sInf C ≤ cost F (adjust v d j) :=
    csInf_le ⟨_,hl⟩ ⟨_,fun y => adj_pos hd1 j y hv,rfl⟩
  exact hx.not_ge ((mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ a)).trans
    (improve hF hd hv hd0 hd1 j h.le))

end
end V88.ExactSupport
