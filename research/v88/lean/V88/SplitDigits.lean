import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.EquivFin

/-! A single reversal fits every cut of a cyclic prime-power digit string.
A letter entering the tile leaves the check, and conversely. -/

namespace V88.Ports

variable {r : ℕ}

def input (s : ℕ) (j : Fin r) : Prop := r ≤ j.val + s

theorem rev_input (s : ℕ) (hs : s ≤ r) (j : Fin r) :
    input (r-s) j.rev ↔ ¬ input s j := by
  simp only [input, Fin.val_rev]
  omega

variable {D : Type*}

def join (s : ℕ) (tile check : Fin r → D) (j : Fin r) : D :=
  if r ≤ j.val + s then tile j else check j.rev

theorem join_tile (s : ℕ) (tile check : Fin r → D) (j : Fin r) (h : input s j) :
    join s tile check j = tile j := by
  unfold input at h
  rw [join, ite_eq_left h]

theorem join_check (s : ℕ) (hs : s ≤ r) (tile check : Fin r → D) (j : Fin r)
    (h : input (r-s) j) : join s tile check j.rev = check j := by
  have hn := (rev_input s hs j.rev).mp (by rwa [Fin.rev_rev])
  unfold input at hn
  rw [join, ite_eq_right hn, Fin.rev_rev]

theorem join_unique (s : ℕ) (hs : s ≤ r) (tile check u : Fin r → D)
    (ht : ∀ j, input s j → u j = tile j)
    (hc : ∀ j, input (r-s) j → u j.rev = check j) :
    u = join s tile check := by
  funext j
  by_cases h : input s j
  · rw [join_tile s tile check j h, ht j h]
  · have hh := (rev_input s hs j).mpr h
    simpa using (hc _ hh).trans (join_check s hs tile check _ hh).symm

end V88.Ports
