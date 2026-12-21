import V88.Pairs

/-! Exact minimum height for any layout of two consecutive slopes. -/

namespace V88.Slope

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem reorder (s : ι → Bool) (t : κ → Bool)
    (ht : count s true = count t true) (hf : count s false = count t false) :
    ∃ e : ι ≃ κ, ∀ i, t (e i) = s i := by
  let f : {i // s i = true} ≃ {j // t j = true} := Fintype.equivOfCardEq (by
    simp only [Fintype.card_subtype, ← count_filter, ht])
  let g : {i // ¬s i = true} ≃ {j // ¬t j = true} := Fintype.equivOfCardEq (by
    simp only [Fintype.card_subtype, Bool.not_eq_true, ← count_filter, hf])
  let a := Equiv.sumCompl (fun i => s i = true)
  let b := Equiv.sumCompl (fun j => t j = true)
  refine ⟨a.symm.trans ((f.sumCongr g).trans b), ?_⟩
  intro i
  obtain ⟨j, rfl⟩ := a.surjective i
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  cases j with
  | inl j => exact (f j).property.trans j.property.symm
  | inr j =>
    have h : t (g j) = false := by simpa using (g j).property
    have k : s j = false := by simpa using j.property
    exact h.trans k.symm

def heights (C : Bool → Point) (tag : ι → Bool) (p : ℕ) : Set ℕ :=
  {L | ∃ f : Form ι, Kills f (fun i => C (tag i)) p ∧
       f (fun _ => unit) ≠ 0 ∧ Bounded f L}

theorem attain_layout (tag : ι → Bool) {C : Bool → Point} {p L : ℕ}
    (h : Attains C (count tag true) (count tag false) p L) :
    L ∈ heights C tag p := by
  obtain ⟨κ, _, s, f, ha, hb, kill, value, bd⟩ := h
  obtain ⟨e, he⟩ := reorder s tag ha hb
  refine ⟨MultilinearMap.domDomCongr e f, ?_, ?_, ?_⟩
  · intro v hv
    rw [MultilinearMap.domDomCongr_apply]
    apply kill
    have eq : changed (fun i => C (s i)) (fun i => v (e i)) =
        changed (fun i => C (tag i)) v := by
      unfold changed
      apply Fintype.sum_equiv e
      intro i
      simp [he]
    exact lt_of_eq_of_lt eq hv
  · rw [MultilinearMap.domDomCongr_apply]
    exact value
  · intro v hv
    exact bd _ (fun i => hv (e i))

/-- The smallest possible maximum absolute coefficient of an integral form
which detects the target but vanishes with fewer than p exceptional slots. -/
theorem least (tag : ι → Bool) (m p : ℕ) (hm : 1 ≤ m) (hp : p ≤ Fintype.card ι) :
    IsLeast (heights (adjacent m (m+1)) tag p)
      (m ^ (p - count tag false) * (m+1) ^ (p - count tag true)) := by
  refine ⟨attain_layout tag (sharp hm (by rw [count_total]; exact hp)), ?_⟩
  rintro L ⟨f, kill, ne, bd⟩
  exact lower f tag p m (m+1) L kill ne bd

end V88.Slope
