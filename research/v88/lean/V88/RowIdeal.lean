import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Span.Basic

/-! Exact simultaneous row maps. One ideal of denominators handles the
whole output matrix, with no freeness assumption on the row module. -/

namespace V88.Records

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

def den (S : Submodule R V) (x : V) : Ideal R :=
  S.comap (LinearMap.toSpanSingleton R V x)

theorem local_global (S : Submodule R V) (x : V) (D : R) (hd : D • x ∈ S) :
    x ∈ S ↔ ∀ I : Ideal R, I.IsMaximal → D ∈ I → ∃ d ∉ I, d • x ∈ S := by
  constructor
  · intro hx I hm _
    exact ⟨1, fun h => hm.ne_top ((Ideal.eq_top_iff_one I).mpr h), by rwa [one_smul]⟩
  intro hloc
  have he : den S x = ⊤ := by
    by_contra hn
    obtain ⟨I,hm,le⟩ := Ideal.exists_le_maximal _ hn
    have dh : D ∈ den S x := hd
    obtain ⟨d,hnd,h⟩ := hloc I hm (le dh)
    exact hnd (le (show d ∈ den S x from h))
  have hone : (1:R) • x ∈ S := (Ideal.eq_top_iff_one _).mp he
  rwa [one_smul] at hone

open Matrix

variable {I J X : Type} [Fintype I]

def right (M : Matrix I X R) : Matrix J I R →ₗ[R] Matrix J X R where
  toFun L := L * M
  map_add' L L' := Matrix.add_mul L L' M
  map_smul' a L := Matrix.smul_mul a L M

theorem integral_map (M : Matrix I X R) (B : Matrix J X R) (D : R)
    (hd : ∃ L, L*M = D • B) :
    (∃ L, L*M = B) ↔
      ∀ P : Ideal R, P.IsMaximal → D ∈ P → ∃ d ∉ P, ∃ L, L*M = d • B :=
  local_global (LinearMap.range (right M)) B D hd

end V88.Records
