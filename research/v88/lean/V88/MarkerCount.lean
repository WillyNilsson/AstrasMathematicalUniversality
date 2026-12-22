import V88.MarkerRead

/-! The exact number of choices needed on every shift by class.
One exposing query per class suffices for the lower bound. -/
namespace V88.Marker
open V88.TraceLoss
noncomputable section

variable {Ω I : Type*}

theorem count [Fintype I] {b : Ω → ℝ} {tag : Ω → I} {s : I → I → ℝ}
    {a c ε : I → ℝ} {k : ℝ} (pos : 0 ≤ k) (low : ∀ p, 0 ≤ b p)
    (label : ∀ i j, s i j = a i ↔ j = i)
    (sep : ∀ i j, s i j = a i ∨ a i+ε i ≤ s i j)
    (cheap : ∀ i, ∃ q, tag q = i ∧ b q < k*ε i)
    (opt : ∀ i, Minimum (fun p => b p+k*s i (tag p)) (c i)) :
    (∃ q : I → Ω, (∀ i, tag (q i) = i) ∧
        ∀ (u : I → ℝ) p, b (q (tag p))+u (tag (q (tag p))) ≤ b p+u (tag p)) ∧
    ∀ (R : Type) [Fintype R] (p : R → Ω),
      (∀ i, ∃ r, b (p r)+k*s i (tag (p r)) = c i) → Fintype.card I ≤ Fintype.card R := by
  have main (i : I) (p : Ω) (hp : b p+k*s i (tag p) = c i) :
      tag p = i ∧ ∀ x, tag x = i → b p ≤ b x := by
    obtain ⟨q,hq,h⟩ := cheap i
    obtain ⟨t,r⟩ := force (s := fun x => s i (tag x)) pos low
      (fun x => sep i (tag x)) ⟨q,(label i _).mpr hq,h⟩ (opt i) p hp
    exact ⟨(label i _).mp t,fun x hx => r x ((label i _).mpr hx)⟩
  constructor
  · choose q hq using fun i => (opt i).2
    have l (i : I) := (main i (q i) (hq i)).1
    refine ⟨q,l,fun u p => ?_⟩
    rw [l]
    exact add_le_add_left ((main (tag p) _ (hq _)).2 p rfl) _
  · intro R _ p use
    choose f hf using use
    have l (i : I) := (main i (p (f i)) (hf i)).1
    refine Fintype.card_le_of_injective f fun i j h => ?_
    exact (l i).symm.trans ((congrArg (fun r => tag (p r)) h).trans (l j))

end
end V88.Marker
