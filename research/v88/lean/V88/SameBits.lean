import V88.AscentDigits

/-! A sum of at most n powers of two equal to 2^n-1 uses each of
the first n exponents exactly once. -/
namespace V88.Repeat
open Finset
noncomputable section

theorem ones (n : ℕ) : (∑ i ∈ range n, (2:ℕ)^i) + 1 = 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    omega

theorem digits {I : Type} {n : ℕ} (f : I → ℕ) (s : Finset I)
    (eq : (∑ i ∈ s, (2:ℕ)^f i)+1 = 2^n) :
    n ≤ s.card ∧ (s.card = n → Set.InjOn f s) := by
  classical
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases h : Set.InjOn f s
    · refine ⟨?_,fun _ => h⟩
      have sub : s.image f ⊆ range n := by
        intro j hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        apply mem_range.mpr
        have l := single_le_sum (f := fun i => (2:ℕ)^f i) (fun _ _ => Nat.zero_le _) hi
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
      have all : s.image f = range n := by
        by_contra bad
        have no : ¬ range n ⊆ s.image f := fun t => bad (Subset.antisymm sub t)
        obtain ⟨i,hi,miss⟩ := not_subset.mp no
        have strict := sum_lt_sum_of_subset (f := fun i => (2:ℕ)^i)
          sub hi miss (by positivity) (fun _ _ _ => by positivity)
        rw [sum_image h] at strict
        have := ones n
        omega
      exact le_of_eq (by rw [← card_image_of_injOn h,all,card_range])
    unfold Set.InjOn at h
    push Not at h
    obtain ⟨i,hi,j,hj,e,diff⟩ := h
    let g (x : I) := if x = i then f i + 1 else f x
    have mem : i ∈ s.erase j := mem_erase.mpr ⟨diff,hi⟩
    have step : (∑ x ∈ s.erase j, (2:ℕ)^g x) + 1 = 2^n := by
      have simp_g (x : I) : (2:ℕ)^g x = 2^f x + if x = i then 2^f j else 0 := by
        by_cases hx : x = i
        · subst x
          simp [g,e,pow_succ,mul_two]
        · simp [g,hx]
      simp_rw [simp_g]
      rw [sum_add_distrib,sum_ite_eq',ite_eq_left mem,sum_erase_add _ _ hj,eq]
    have low := (ih _ (erase_ssubset hj) g step).1
    rw [card_erase_of_mem hj] at low
    have pos := card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
    exact ⟨by omega,by intro; omega⟩

end
end V88.Repeat
