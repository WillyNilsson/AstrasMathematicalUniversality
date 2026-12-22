import V88.BestScore
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Valuation.Basic

/-! Row spans in the character basis. Powers use any nonzero nonunit
of a domain. Only the application requires a uniformizer. -/

namespace V88.Charges

open Submodule
open scoped Classical
noncomputable section

variable {ι G R : Type} [AddCommMonoid G] [CommRing R] (z : R)

def row (x : G) (a : ℕ) : G → R := fun y => if y = x then z ^ a else 0

def rows (g : ι → G) (w : ι → ℕ) : Submodule R (G → R) :=
  span R (Set.range fun l : List ι => row z (l.map g).sum (l.map w).sum)

omit [AddCommMonoid G] in
theorem later {x : G} {a b : ℕ} (h : a ≤ b) {S : Submodule R (G → R)}
    (m : row z x a ∈ S) : row z x b ∈ S := by
  obtain ⟨r, hr⟩ := pow_dvd_pow z h
  have he : row z x b = r • row z x a := by
    funext y
    by_cases h : y = x
    · simp [row, h, hr, mul_comm]
    simp [row, h]
  rw [he]
  exact S.smul_mem r m

variable (g : ι → G) (w : ι → ℕ)

theorem plain (l : List ι) : total 0 w l = (l.map w).sum := by
  simpa using excess 0 w l

theorem first_row (hg : covers g) (x : G) : row z x (level 0 g w x) ∈ rows z g w := by
  obtain ⟨l,rfl,h⟩ := attain 0 g w hg x
  rw [← h, plain]
  exact subset_span (Set.mem_range_self l)

theorem normal (hg : covers g) :
    rows z g w = span R (Set.range fun x => row z x (level 0 g w x)) := by
  refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
  · rintro _ ⟨l, rfl⟩
    refine later z ?_ (subset_span (Set.mem_range_self (l.map g).sum))
    rw [← plain]
    exact upper 0 g w l
  rintro _ ⟨x, rfl⟩
  exact first_row z g w hg x

theorem column {f : G → R} (h : f ∈ rows z g w) (x : G) :
    z ^ level 0 g w x ∣ f x := by
  induction h using span_induction with
  | mem f h =>
    obtain ⟨l,rfl⟩ := h
    by_cases e : x = (l.map g).sum
    · subst x
      simp only [row, ite_true]
      rw [← plain]
      exact pow_dvd_pow z (upper 0 g w l)
    simp [row, e]
  | zero => simp
  | add _ _ _ _ ih jh => exact dvd_add ih jh
  | smul a _ _ ih => exact dvd_mul_of_dvd_right ih a

variable [IsDomain R]

theorem accepted (hz : z ≠ 0) (hn : ¬ IsUnit z) (hg : covers g) (x : G) (t : ℕ) :
    row z x t ∈ rows z g w ↔ level 0 g w x ≤ t := by
  refine ⟨fun h => ?_, fun h => later z h (first_row z g w hg x)⟩
  apply (pow_dvd_pow_iff hz hn).mp
  simpa only [row, ite_true] using column z g w h x

theorem comparison (hz : z ≠ 0) (hn : ¬ IsUnit z) (hg : covers g)
    {κ : Type} (f : κ → G) (a : κ → ℕ) (hf : covers f) :
    rows z f a ≤ rows z g w ↔ ∀ x, level 0 g w x ≤ level 0 f a x := by
  rw [normal z f a hf, span_le]
  constructor
  · intro h x
    exact (accepted z g w hz hn hg x _).mp (h (Set.mem_range_self x))
  rintro h _ ⟨x, rfl⟩
  exact (accepted z g w hz hn hg x _).mpr (h x)

end
end V88.Charges
