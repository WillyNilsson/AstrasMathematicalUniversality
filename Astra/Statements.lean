module

public import Astra.Rate

/-!
# Statements with all covering definitions expanded

These public statements use only standard Lean and Mathlib notions. They
are intended to be read independently of the internal construction.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Filter Topology

/-- The worst asymptotic binary density in Conjecture 1.1 of Krivelevich,
Sudakov and Vu. The sInf is over cardinalities of ordinary radius-r covers. -/
theorem ksv (r : ℕ) (rp : 1 ≤ r) :
    limsup (fun n : ℕ =>
      ((sInf {m : ℕ | ∃ C : Finset (Fin n → ZMod 2),
        (∀ x, ∃ y ∈ C, hammingDist x y ≤ r) ∧ C.card = m} : ℕ) : ℝ) *
      (∑ j ∈ range (r+1), n.choose j : ℕ) / 2^n) atTop = 1 :=
  (ballDensity_tendsto_one r rp).limsup_eq

/-- Expanded form of the exact-sphere limit. The limit is taken over
all natural lengths. -/
theorem exactAllLengths (r : ℕ) (rp : 1 ≤ r) :
    Tendsto (fun n : ℕ =>
      ((sInf {m : ℕ | ∃ C : Finset (Fin n → ZMod 2),
        (∀ x, ∃ y ∈ C, hammingDist x y = r) ∧ C.card = m} : ℕ) : ℝ) *
      n.choose r / 2^n) atTop (𝓝 1) :=
  exactDensity_tendsto_one r rp

end Astra.Hamming
