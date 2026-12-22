import V88.Change

/-! A transfer lemma for the actual source functionals. Use the same argument
for any homomorphism that preserves and reflects the asymptotic relation. -/

open Finset Tensor TensorClass Real
open scoped Pointwise

noncomputable section

namespace V88.Change

variable {A B V : Type} [ValuedSeminormedRing A] [ValuedSeminormedRing B]
    (f : A →+* B)

/-- Preservation and reflection on a fixed set of sites. -/
def Transfers (V : Type) : Prop :=
  ∀ (p : TensorClass A V × ℝ) (D : Set (TensorClass A V × ℝ)),
    up f p ≼ up f '' D ↔ p ≼ D

variable (tr : Transfers f V)
include tr

theorem pull_test (G : Functional B V) (p : TensorClass A V × ℝ)
    (D : Set (TensorClass A V × ℝ)) (h : p ≼ D)
    (le : ∀ q ∈ D, G (TensorClass.map f q.1) ≤ exp q.2) :
    G (TensorClass.map f p.1) ≤ exp p.2 := by
  have hp := (tr p D).mpr h
  have bound : ∀ q ∈ up f '' D, G q.1 ≤ exp q.2 := by
    rintro _ ⟨q, hq, rfl⟩
    exact le q hq
  have res := G.isAsympMonotone.le_exp (p := up f p) (B := up f '' D) hp bound
  exact res

/-- Pull a functional back to the original coefficient ring. -/
def restrict (G : Functional B V) : Functional A V where
  __ := G.compAddMonoidHom (TensorClass.map f)
  isAsympMonotone'.nonneg _ := G.nonneg _
  isAsympMonotone'.le_exp {p C} h le := pull_test f tr G p C h le

omit tr in
theorem finite (o : V) (F : Functional A V) :
    ∀ a : TensorClass B V, ∃ x, (a, x) ≼ (F.logBounds.map (up f) : Set _) := by
  apply exists_rel_of_wire_le o
  intro p
  let a := wire A o p Bool
  have mem : (a, log (F a)) ∈ F.logBounds := le_exp_log _
  refine ⟨up f (a, log (F a)), ⟨_, mem, rfl⟩, ?_⟩
  change wire B o p Bool ≤ TensorClass.map f (wire A o p Bool)
  simp [wire]

theorem old_bound (F : Functional A V) (b : TensorClass A V) (y : ℝ)
    (h : up f (b, y) ≼ up f '' (F.logBounds : Set _)) : F b ≤ exp y := by
  have back := (tr (b,y) F.logBounds).mp h
  have res := F.isAsympMonotone.le_exp (p := (b,y)) (B := F.logBounds) back (fun _ hq => hq)
  exact res

/-- On a nonempty site set every functional extends, with its old values. -/
theorem extend (o : V) (F : Functional A V) :
    ∃ G : Functional B V, ∀ b, G (TensorClass.map f b) = F b := by
  obtain ⟨G, _, same⟩ := F.exists_comp_eq (finite f o F) (TensorClass.map f)
    (fun q hq => ⟨q, hq, rfl⟩) (old_bound f tr F)
  exact ⟨G, same⟩

end V88.Change
