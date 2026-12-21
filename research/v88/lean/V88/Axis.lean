import V88.ComplexMasks

/-! Taking one more finite sum on an array with differently sized axes. -/

open Finset
open Fintype (card)
open scoped Classical

noncomputable section

namespace V88.Axis

variable {V : Type} [Fintype V] [DecidableEq V]
    {I : V → Type} [∀ v, Fintype (I v)] {R : Type} [CommSemiring R]

/-- Sum over S, leaving all other indices fixed as in a. -/
def slice (S : Finset V) (a : ∀ v, I v) (x : (∀ v, I v) → R) : R :=
  ∑ t : ∀ v, I v, if ∀ w ∉ S, t w = a w then x t else 0

@[simp] theorem slice_empty (a : ∀ v, I v) (x : (∀ v, I v) → R) :
    slice ∅ a x = x a := by
  simp [slice, ← funext_iff]

@[simp] theorem slice_full (a : ∀ v, I v) (x : (∀ v, I v) → R) :
    slice univ a x = ∑ t, x t := by simp [slice]

theorem insert_mul (S : Finset V) {v : V} (hv : v ∉ S) (a : ∀ w, I w)
    (x : (∀ w, I w) → R) (c : I v → R) :
    slice (insert v S) a (fun t => c (t v) * x t) =
      ∑ i, c i * slice S (Function.update a v i) x := by
  simp only [slice, mul_sum]
  rw [sum_comm (s := (univ : Finset (I v)))]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_eq_single_of_mem (t v) (mem_univ _)]
  · have eq : (∀ w ∉ insert v S, t w = a w) ↔
        (∀ w ∉ S, t w = Function.update a v (t v) w) := by
      constructor
      · intro same w hw
        by_cases hit : w = v
        · subst w
          simp
        · rw [Function.update_of_ne hit]
          exact same w (by simp [hit, hw])
      · intro same w hw
        obtain ⟨ne, miss⟩ := not_or.mp (mt mem_insert.mpr hw)
        exact (same w miss).trans (Function.update_of_ne ne _ _)
    simp only [eq, mul_ite, mul_zero]
  · intro j _ ne
    have miss : ¬∀ w ∉ S, t w = Function.update a v j w := by
      intro h
      exact ne (by simpa using (h v hv).symm)
    simp [miss]

theorem insert_sum (S : Finset V) {v : V} (hv : v ∉ S) (a : ∀ w, I w)
    (x : (∀ w, I w) → R) :
    slice (insert v S) a x = ∑ i, slice S (Function.update a v i) x := by
  simpa using insert_mul S hv a x (fun _ => 1)

/-- The tensor after applying exactly the chosen rows on S. -/
def applyRows (S : Finset V) (a : ∀ w, I w) (x : (∀ w, I w) → ℂ)
    (c : ∀ w, I w → ℤ) :=
  slice S a (fun t => (∏ w ∈ S, (c w (t w) : ℂ)) * x t)

theorem one_more (S : Finset V) {v : V} (hv : v ∉ S) (a : ∀ w, I w)
    (x : (∀ w, I w) → ℂ) (c : ∀ w, I w → ℤ) :
    applyRows (insert v S) a x c = Signs.value (c v)
      (fun i => applyRows S (Function.update a v i) x c) := by
  simp only [applyRows, prod_insert hv, mul_assoc]
  exact insert_mul S hv a _ (fun i => (c v i : ℂ))

theorem rows_eq (S : Finset V) (a : ∀ w, I w)
    (x : (∀ w, I w) → ℂ) (c d : ∀ w, I w → ℤ)
    (agree : ∀ w ∈ S, c w = d w) :
    applyRows S a x c = applyRows S a x d := by
  have eq (t : ∀ w, I w) : (∏ w ∈ S, (c w (t w) : ℂ)) = ∏ w ∈ S, (d w (t w) : ℂ) :=
    prod_congr rfl fun w hw => by rw [agree w hw]
  simp only [applyRows, eq]

end V88.Axis
