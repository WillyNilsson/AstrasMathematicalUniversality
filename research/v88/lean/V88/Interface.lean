import V88.Twins

/-!
The first interface in equations (2) and (3) of chain.md with the target
center basis fixed in turn. No nondegeneracy is assumed for the local
maps. Only the prescribed endpoint updates must be injective.
-/

open Finset Submodule
open Fintype (card)
open scoped Classical

noncomputable section

namespace V88.Join

variable {K Z I R S U X : Type} [Field K] [AddCommGroup Z] [Module K Z]
    [AddCommGroup U] [Module K U]

/-- Initial pairs have indices (x,y). Next pairs have indices (v,i),
enumerated column first. The target pairs also have indices (s,j).
The two numbers of rows need not coincide. -/
structure Interface (K U Z X S I R : Type) [Field K] [AddCommGroup U] [Module K U] where
  A : U →ₗ[K] (X × I → K)
  c : X × I → S × I → S × I → K
  p : X → S → I → R → Z
  q : X → S → I → S → K

variable [Fintype I] [Fintype S] [Fintype X]
    {row : S → I → R} {C : S × I → U →ₗ[K] Z}
    {L : Interface K U Z X S I R}

def Exact (row : S → I → R) (C : S × I → U →ₗ[K] Z)
    (L : Interface K U Z X S I R) : Prop :=
  ∀ (u : U) (e : S × I),
    (∑ a : X × I, (L.A u a) •
      ∑ b : S × I, L.c a b e • raw (L.p a.1) (L.q a.1) a.2 b) =
      Pi.single e.1 (Pi.single (row e.1 e.2) (C e u))

theorem Exact.inj [Nonempty I] [Nonempty S] (h : Exact row C L)
    (good : ∀ e, Function.Injective (C e)) : Function.Injective L.A := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (S × I))
  intro u w hw
  have eq := h u e
  rw [hw, h w e] at eq
  apply good e
  simpa using (congrFun (congrFun eq e.1) (row e.1 e.2)).symm

theorem Exact.slice (h : Exact row C L)
    (E : U ≃ₗ[K] (X × I → K)) (same : ∀ u, L.A u = E u) (x : X) :
    Fits row (fun s i j => C (s,i) (E.symm (Pi.single (x,j) 1))) (L.p x) (L.q x) := by
  intro y e
  apply (mem_span_range_iff_exists_fun K).mpr
  refine ⟨fun b => L.c (x,y) b e, ?_⟩
  have eq := h (E.symm (Pi.single (x,y) 1)) e
  rw [same, LinearEquiv.apply_symm_apply] at eq
  simpa [label, entry, Pi.single_apply] using eq

omit [Fintype X] [Fintype I] [Fintype S] in
theorem slice_independent (good : ∀ e, Function.Injective (C e))
    (E : U ≃ₗ[K] (X × I → K)) (x : X) (s : S) (i : I) :
    LinearIndependent K (fun j => C (s,i) (E.symm (Pi.single (x,j) 1))) := by
  have h := (Pi.linearIndependent_single_one (X × I) K).comp (fun j : I => (x,j))
    (by intro j k eq; simpa using eq)
  exact (h.map' E.symm.toLinearMap (LinearMap.ker_eq_bot.mpr E.symm.injective)).map'
    (C (s,i)) (LinearMap.ker_eq_bot.mpr (good _))

theorem Exact.twins [Nonempty X] [FiniteDimensional K U] (h : Exact row C L)
    (size : Module.finrank K U = card (X × I))
    (edges : ∀ s, Function.Injective (row s)) (good : ∀ e, Function.Injective (C e))
    (s : S) : card I ≤ #(Join.twins row s) := by
  cases isEmpty_or_nonempty I with
  | inl he => simp
  | inr ho =>
    let : Nonempty S := ⟨s⟩
    obtain ⟨x⟩ := ‹Nonempty X›
    have bij : Function.Bijective L.A :=
      ⟨h.inj good, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simpa using size) (f := L.A)).mp (h.inj good)⟩
    let E := LinearEquiv.ofBijective L.A bij
    exact necessary edges (slice_independent good E x) (h.slice E (fun _ => rfl) x) s

end V88.Join
