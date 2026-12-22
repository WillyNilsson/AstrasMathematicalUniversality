import V88.MarkerLine

/-! No margin between distinct rows and no bound on intercepts
enter the size of the box. All unit shifts work at the same point. -/
namespace V88.Marker
open Finset
noncomputable section

variable {I Z : Type*} [Fintype I] [Fintype Z] [Nonempty I] [Nonempty Z] {L : ℕ}

theorem grid (b : Z → ℝ) (s : Z → I → ℝ)
    (big : Fintype.card Z*Fintype.card Z-Fintype.card Z < L) :
    ∃ (x : I → Fin L) (p : Z), (∀ q, line b s p x ≤ line b s q x) ∧
      ∀ i q, line b s p x+s p i ≤ line b s q x+s q i := by
  classical
  let W := (univ : Finset Z).offDiag
  have lg : Fintype.card ↥W < L := by
    rw [Fintype.card_coe]
    simpa only [W,offDiag_card,card_univ] using big
  have peak (w : W) : ∃ j, ∀ i, s w.val.1 i-s w.val.2 i ≤ s w.val.1 j-s w.val.2 j := by
    obtain ⟨j,-,h⟩ := exists_max_image univ
      (fun i => s w.val.1 i-s w.val.2 i) univ_nonempty
    exact ⟨j,fun i => h i (mem_univ _)⟩
  choose dir mx using peak
  let bad (w : W) (x : I → Fin L) := switch b s w.val.1 w.val.2 (dir w) x
  obtain ⟨x,ok⟩ := box dir bad (fun _ _ _ a c e => unique a c e) lg
  obtain ⟨p,-,minp⟩ := exists_min_image univ (fun q => line b s q x) univ_nonempty
  have h (q : Z) := minp q (mem_univ q)
  refine ⟨x,p,h,fun i q => ?_⟩
  by_cases e : p = q
  · rw [e]
  let w : W := ⟨(p,q),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,e⟩⟩
  have g : s p i-s q i ≤ s p (dir w)-s q (dir w) := mx w i
  exact le_of_not_gt fun t => ok w ⟨h q,lt_of_lt_of_le (by linarith only [t]) g⟩

end
end V88.Marker
