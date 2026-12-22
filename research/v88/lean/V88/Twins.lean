import V88.Factors

/-!
For each column there must be at least as many columns with that very
same neighborhood (including itself) as there are choices in a column.
-/

open Finset Submodule
open Fintype (card)
open scoped Classical

noncomputable section

namespace V88.Join

variable {K Z I R S : Type} [Field K] [AddCommGroup Z] [Module K Z]
    {row : S → I → R} {z : S → I → I → Z}
    {p : S → I → R → Z} {q : S → I → S → K}
    [Fintype I] [Fintype S]

omit [Fintype I] [Fintype S] in
theorem support (nz : ∀ s i, LinearIndependent K (z s i)) (s : S) (y : I) (r : R) :
    r ∈ Set.range (row s) ↔
      ∃ f ∈ span K (Set.range (entry row z s y)), f r ≠ 0 := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_, mem K (entry row z s y) i, by simpa [entry] using (nz s i).ne_zero y⟩
  rintro ⟨f,hm,ne⟩
  by_contra h
  apply ne
  clear ne
  induction hm using span_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    exact Pi.single_eq_of_ne (by intro e; exact h ⟨i,e.symm⟩) _
  | zero => rfl
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul a _ _ ha => simp [ha]

theorem matching (edges : ∀ s, Function.Injective (row s))
    (nz : ∀ s i, LinearIndependent K (z s i)) (fit : Fits row z p q)
    {v s t : S} {y j : I} (a : q v y s ≠ 0) (b : q v j t ≠ 0) :
    Set.range (row s) = Set.range (row t) := by
  ext r
  rw [support nz s y r, support nz t j r, ← active edges nz fit a,
    ← active edges nz fit b]

theorem hit (nz : ∀ s i, LinearIndependent K (z s i)) (fit : Fits row z p q)
    (s : S) (y : I) : ∃ v, q v y s ≠ 0 := by
  by_contra! h
  obtain ⟨c, eq⟩ := (mem_span_range_iff_exists_fun K).mp (fit y (s,y))
  have g : z s y y = 0 := by
    simpa [sum_apply, label, entry, raw, h] using
      (congrFun (congrFun eq s) (row s y)).symm
  exact (nz s y).ne_zero y g

/-- Count columns with the same set of rows. The reference column counts. -/
def twins (row : S → I → R) (s : S) : Finset S :=
  univ.filter (fun t => Set.range (row t) = Set.range (row s))

theorem necessary (edges : ∀ s, Function.Injective (row s))
    (nz : ∀ s i, LinearIndependent K (z s i)) (fit : Fits row z p q) (s : S) :
    card I ≤ #(twins row s) := by
  cases isEmpty_or_nonempty I with
  | inl he => simp
  | inr ho =>
    obtain ⟨y⟩ := ho
    obtain ⟨v,hv⟩ := hit nz fit s y
    refine many (q v) (factors edges nz fit v y).2 _ ?_
    intro j t ne
    exact mem_filter.mpr ⟨mem_univ _, matching edges nz fit ne hv⟩

theorem impossible [Nonempty S] [Nontrivial I]
    (edges : ∀ s, Function.Injective (row s))
    (unique : Function.Injective (fun s => Set.range (row s)))
    (nz : ∀ s i, LinearIndependent K (z s i)) : ¬ Fits row z p q := by
  intro fit
  obtain ⟨s⟩ := ‹Nonempty S›
  have one : twins row s = {s} := by
    ext t
    simp [twins, show Set.range (row t) = Set.range (row s) ↔ t = s from unique.eq_iff]
  have h := necessary edges nz fit s
  rw [one, card_singleton] at h
  exact (not_lt.mpr h) (Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial I›)

end V88.Join
