import V87.Pair

/-!
The strongest two-label deletion in the two three-corner experiments.
The site set and width are abstract. The proof uses the actual price
order for the upper bounds and gives an explicit witness for each value.
-/

open Finset Real OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

noncomputable section

namespace V87.Pair

abbrev Input := Bool × Bool × Bool

variable {S : Type} (a b c : S)

def free : View S Input :=
  View.copy a Prod.fst ⊔ View.copy b (fun x => x.2.1) ⊔ View.copy c (fun x => x.2.2)

def parity : View S Input :=
  View.copy a Prod.fst ⊔ View.copy b (fun x => x.2.1) ⊔
    View.copy c (fun x => xor x.1 x.2.1)

variable [DecidableEq S]

private theorem free_cover (x : Bool → Input) : active (free a b c) x ⊆ {a, b, c} := by
  intro t ht
  simp only [mem_active, free, View.rel_sup, View.rel_copy] at ht
  simp only [mem_insert, mem_singleton]
  tauto

private theorem parity_cover (x : Bool → Input) :
    active (parity a b c) x ⊆ {a, b} ∨ active (parity a b c) x ⊆ {a, c} ∨
    active (parity a b c) x ⊆ {b, c} := by
  by_cases f : (x false).1 = (x true).1
  · right; right
    intro t ht
    simp only [mem_active, parity, View.rel_sup, View.rel_copy] at ht
    simp only [mem_insert, mem_singleton]
    tauto
  by_cases g : (x false).2.1 = (x true).2.1
  · right; left
    intro t ht
    simp only [mem_active, parity, View.rel_sup, View.rel_copy] at ht
    simp only [mem_insert, mem_singleton]
    tauto
  have eq : ∀ i j k l : Bool, i ≠ k → j ≠ l → xor i j = xor k l := by decide
  have h := eq _ _ _ _ f g
  left
  intro t ht
  simp only [mem_active, parity, View.rel_sup, View.rel_copy] at ht
  simp only [mem_insert, mem_singleton]
  tauto

private theorem all_witness :
    active (free a b c) (fun d => (d, d, d)) = {a, b, c} := by
  ext t
  simp [free]
  tauto

private theorem ab_witness :
    active (parity a b c) (fun d => (d, d, false)) = {a, b} := by
  ext t
  simp [parity]
  tauto

private theorem ac_witness :
    active (parity a b c) (fun d => (d, false, false)) = {a, c} := by
  ext t
  simp [parity]
  tauto

private theorem bc_witness :
    active (parity a b c) (fun d => (false, d, false)) = {b, c} := by
  ext t
  simp [parity]
  tauto

variable {K : Type} [Zero S] [Field K]
  {w : Finset S → ℝ} {v : AbsoluteValue K ℝ} (p : Price w v)

def offers (V : View S Input) : Set ℝ :=
  {r | ∃ x : Bool → Input, Function.Injective x ∧ p.center (V.comap x) = r}

private theorem cover_bound {V : View S Input} {x : Bool → Input} {s : Finset S}
    (h : active V x ⊆ s) :
    p.center (V.comap x) ≤ w (insert 0 s) * log 2 := by
  have e : p.center (View.copies s (id : Bool → Bool)) = w (insert 0 s) * log 2 := by
    rw [p.center_copies]
    simp [Nat.card_eq_fintype_card]
  rw [← e, reduce]
  exact p.center_mono fun {_ _ _} hr ht => hr (h ht)

theorem free_max : IsGreatest (offers p (free a b c)) (w {0, a, b, c} * log 2) := by
  constructor
  · refine ⟨fun d => (d, d, d), fun _ _ h => congr_arg Prod.fst h, ?_⟩
    rw [value, all_witness]
  · rintro _ ⟨x, _, rfl⟩
    exact cover_bound p (free_cover a b c x)

theorem parity_max : IsGreatest (offers p (parity a b c))
    (max (w {0, a, b} * log 2) (max (w {0, a, c} * log 2) (w {0, b, c} * log 2))) := by
  have mem : ∀ {u v : ℝ} {D : Set ℝ}, u ∈ D → v ∈ D → max u v ∈ D := by
    intro u v D hu hv
    rcases le_total u v with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  constructor
  · apply mem
    · refine ⟨fun d => (d, d, false), fun _ _ h => congr_arg Prod.fst h, ?_⟩
      rw [value, ab_witness]
    apply mem
    · refine ⟨fun d => (d, false, false), fun _ _ h => congr_arg Prod.fst h, ?_⟩
      rw [value, ac_witness]
    · refine ⟨fun d => (false, d, false), fun _ _ h => congr_arg (fun i : Input => i.2.1) h, ?_⟩
      rw [value, bc_witness]
  · rintro _ ⟨x, _, rfl⟩
    rcases parity_cover a b c x with h | h | h
    · exact le_max_of_le_left (cover_bound p h)
    · exact le_max_of_le_right (le_max_of_le_left (cover_bound p h))
    · exact le_max_of_le_right (le_max_of_le_right (cover_bound p h))

end V87.Pair
