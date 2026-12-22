import V88.Exchange

/-!
The restricted first interface of a chain. Fix the initial row. S is
the column alphabet, I enumerates choices in a column or in a row.
The endpoint Z and the vectors delivered by the suffix are arbitrary.
-/

open Finset Submodule
open Fintype (card)
open scoped Classical

noncomputable section

namespace V88.Join

variable {K Z I R S : Type} [Field K] [AddCommGroup Z] [Module K Z]
    {row : S → I → R} {z : S → I → I → Z}
    {p : S → I → R → Z} {q : S → I → S → K}

/-- The factor on the row and final endpoint after fixing a target column. -/
def entry (row : S → I → R) (z : S → I → I → Z) (s : S) (y i : I) : R → Z :=
  Pi.single (row s i) (z s i y)

/-- One output pair and one choice of the initial column. -/
def label (row : S → I → R) (z : S → I → I → Z) (y : I) (e : S × I) : S → R → Z :=
  Pi.single e.1 (entry row z e.1 y e.2)

/-- A possible summand, with v and i enumerating the next input pair.
The second observer does not see i. The later output does not see y. -/
def raw (p : S → I → R → Z) (q : S → I → S → K) (y : I) (e : S × I)
    (s : S) : R → Z := q e.1 y s • p e.1 e.2

def Fits (row : S → I → R) (z : S → I → I → Z)
    (p : S → I → R → Z) (q : S → I → S → K) : Prop :=
  ∀ y e, label row z y e ∈ span K (Set.range (raw p q y))

variable [Fintype I] [Fintype S]

set_option maxHeartbeats 1400000 in
theorem targets (edges : ∀ s, Function.Injective (row s))
    (nz : ∀ s i, LinearIndependent K (z s i)) :
    LinearIndependent K (fun a : S × I × I => label row z a.2.2 (a.1,a.2.1)) :=
  disjoint (K := K) (id : S → S) Function.injective_id
    (fun s (t : I × I) => entry row z s t.2 t.1)
    fun s => disjoint (K := K) (row s) (edges s) (z s) (nz s)

set_option maxHeartbeats 1200000 in
theorem saturate (edges : ∀ s, Function.Injective (row s))
    (nz : ∀ s i, LinearIndependent K (z s i)) (fit : Fits row z p q) :
    LinearIndependent K (fun a : S × I × I => raw p q a.2.2 (a.1,a.2.1)) := by
  refine (exchange _ (fun a : S × I × I => raw p q a.2.2 (a.1,a.2.1))
    (targets edges nz) le_rfl ?_).1
  intro a
  exact span_mono (by rintro _ ⟨⟨v,i⟩,rfl⟩; exact ⟨(v,i,a.2.2),rfl⟩)
    (fit a.2.2 (a.1,a.2.1))

theorem reverse_span (edges : ∀ s, Function.Injective (row s))
    (nz : ∀ s i, LinearIndependent K (z s i)) (fit : Fits row z p q) (y : I) :
    span K (Set.range (raw p q y)) = span K (Set.range (label row z y)) := by
  have li : LinearIndependent K (label row z y) :=
    (targets edges nz).comp (fun a : S × I => (a.1,a.2,y))
      (by rintro ⟨s,i⟩ ⟨t,j⟩ eq; simpa using eq)
  exact (exchange _ _ li le_rfl (fit y)).2

end V88.Join
