module

public import Astra.Primary
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Interpolation for exact-distance generation

The Vandermonde lift is the exact-distance extension used in §2 of the
manuscript by Jz-zzz123. Here it applies to multiple targets and an
exceptional set. No restriction is imposed on the distribution of witnesses.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical Matrix
noncomputable section

variable {I G K : Type} [AddCommGroup G] [Field K] {r : ℕ}

/-- One copy of each position for each scalar. -/
def lifted (r : ℕ) (c : I → G) (β : I ↪ K) (p : I × K) : G × (Fin r → K) :=
  (c p.1, fun j => β p.1 ^ j.val * p.2)

/-- Any r distinct labels give all r-tuples of extra coordinates. -/
theorem interpolate (b : Fin r ↪ K) (z : Fin r → K) :
    ∃ x : Fin r → K, ∀ j : Fin r, ∑ i, b i ^ j.val * x i = z j := by
  let M := (Matrix.vandermonde (fun i => b i))ᵀ
  have inv : IsUnit M.det := by
    rw [isUnit_iff_ne_zero,Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr b.injective
  refine ⟨M⁻¹.mulVec z,?_⟩
  have eq : M.mulVec (M⁻¹.mulVec z) = z := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv M inv,Matrix.one_mulVec]
  intro j
  exact congrFun eq j

theorem Generates.lift [Fintype K] {c : I → G} {T E : Finset G}
    (gen : Generates r c T E) (β : I ↪ K) :
    Generates r (lifted r c β) (T ×ˢ {0}) (E ×ˢ univ) := by
  rintro ⟨g,z⟩ hg
  obtain ⟨t,ht,A,sz,eq⟩ := gen g (fun h => hg (mem_product.mpr ⟨h,mem_univ _⟩))
  let f : Fin r ≃ A := (Fintype.equivFinOfCardEq (by simpa using sz)).symm
  let e : Fin r ↪ I := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
  have em : univ.map e = A := by
    ext a
    rw [mem_map]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact (f i).property
    · intro ha
      obtain ⟨i,hi⟩ := f.surjective ⟨a,ha⟩
      exact ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  obtain ⟨x,hx⟩ := interpolate (e.trans β) z
  let p : Fin r ↪ I × K :=
    ⟨fun i => (e i,x i), fun _ _ h => e.injective (congrArg Prod.fst h)⟩
  refine ⟨(t,0),mem_product.mpr ⟨ht,mem_singleton_self _⟩,univ.map p,by simp,?_⟩
  rw [sum_map]
  apply Prod.ext
  · rw [Prod.fst_add,Prod.fst_sum]
    rw [←em,sum_map] at eq
    exact eq
  · rw [Prod.snd_add,Prod.snd_sum,zero_add]
    funext j
    rw [Finset.sum_apply j univ (fun i => (lifted r c β (p i)).2)]
    exact hx j

end
end Astra.Hamming
