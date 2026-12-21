import V87.Pair

/-!
When do all coefficient responses of a centered price identify the
local equivalence relations? Distinguishing the widths of subsets
with the center adjoined is necessary and sufficient.
-/

open Finset Function Real OAI.NumberTheory.ExtendedRiemannHypothesis

noncomputable section

namespace V87.Identification

variable {S K : Type} [Zero S] [DecidableEq S] [Field K]
  {w : Finset S → ℝ} {v : AbsoluteValue K ℝ} (p : Price w v)

def separates (w : Finset S → ℝ) (s : Finset S) : Prop :=
  ∀ a ⊆ s, ∀ b ⊆ s, w (insert 0 a) = w (insert 0 b) → insert 0 a = insert 0 b

def inside {X : Type} (V : View S X) (s : Finset S) : Prop :=
  ∀ t, t ∉ s → ∀ x y, V.rel t x y

def identifies (s : Finset S) : Prop :=
  ∀ {X : Type} [Fintype X] (V W : View S X), inside V s → inside W s →
    (∀ a : X → K, p.cost V.center a = p.cost W.center a) → V.center = W.center

variable {s : Finset S} {X : Type} {V W : View S X}

omit [Zero S] in
private theorem sub (h : inside V s) (x : Bool → X) : Pair.active V x ⊆ s := by
  intro t ht
  by_contra hn
  exact (Pair.mem_active V x t).mp ht (h t hn _ _)

theorem pairs (sep : separates w s) (hV : inside V s) (hW : inside W s)
    (test : ∀ x : Bool → X, Injective x →
      p.center (V.comap x) = p.center (W.comap x)) :
    V.center = W.center := by
  apply View.center_ext
  intro t ht a b
  by_cases hab : a = b
  · subst b
    exact iff_of_true (V.refl ..) (W.refl ..)
  let x : Bool → X := fun k => if k then b else a
  have inj : Injective x := by
    intro i j h
    cases i <;> cases j <;> simp [x, hab, Ne.symm hab] at h ⊢
  have eq := test x inj
  rw [Pair.value, Pair.value] at eq
  have pos : 0 < log 2 := log_pos (by norm_num)
  have same := sep _ (sub hV x) _ (sub hW x) (mul_right_cancel₀ pos.ne' eq)
  have rel : t ∈ insert 0 (Pair.active V x) ↔ t ∈ insert 0 (Pair.active W x) := by rw [same]
  exact not_iff_not.mp (by simpa [ht,x] using rel)

theorem sufficient (sep : separates w s) : identifies p s := by
  intro X i V W hV hW eq
  apply pairs p sep hV hW
  intro x inj
  rw [← WithBot.coe_eq_coe, Price.coe_center, Price.coe_center,
    ← View.comap_center V x inj, ← View.comap_center W x inj,
    Price.cost_comap, Price.cost_comap, eq]

private theorem centered (a : Finset S) :
    (View.copies a (id : Bool → Bool)).center = View.copies (insert 0 a) id := by
  ext
  simp only [View.rel_center, View.rel_copies, id_eq, mem_insert, or_imp]
  exact and_comm

theorem necessary (h : identifies p s) : separates w s := by
  intro a ha b hb eq
  have loc (c : Finset S) (hc : c ⊆ s) : inside (View.copies c (id : Bool → Bool)) s := by
    intro t ht _ _ hm
    exact False.elim (ht (hc hm))
  have same := h _ _ (loc a ha) (loc b hb) (by
    intro z
    rw [centered, centered, Diagonal.weighted p _ z (insert_nonempty ..),
      Diagonal.weighted p _ z (insert_nonempty ..), eq])
  rw [centered, centered] at same
  ext t
  have rel : (View.copies (insert 0 a) id).rel t false true ↔
      (View.copies (insert 0 b) id).rel t false true := by rw [same]
  simpa only [View.rel_copies, id_eq, Bool.false_eq_true, imp_false, not_iff_not] using rel

theorem criterion : identifies p s ↔ separates w s :=
  ⟨necessary p, sufficient p⟩

end V87.Identification
