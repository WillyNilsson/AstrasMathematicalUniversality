module

public import Astra.Expand
public import Astra.Lift
public import Mathlib.FieldTheory.Finite.Extension

/-!
# Interpolation on the rows incident to a single edge

Only a small set of row planes needs to be prescribed at a time.
Evaluate two polynomials in a finite extension and apply a linear
retraction to each value. The coefficient space is over the extension,
but all maps used in the rank argument remain linear over the base field.
-/
@[expose] public section

namespace Astra.Hamming.LocalPlanes
open Finset Green40Record.RFSpread
open scoped Classical
noncomputable section

variable {m r d c : ℕ} {Y K L : Type} [Field K] [Field L]

def readPoly (d : ℕ) (b : L) : (Fin d → L) →ₗ[L] L where
  toFun x := ∑ i, b^i.val*x i
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' t x := by simp [mul_sum,mul_left_comm]

theorem evaluate [Fintype L] (e : Y ↪ L) (S : Finset Y) (small : S.card ≤ d)
    (room : d ≤ Fintype.card L) (v : Y → L) :
    ∃ x : Fin d → L, ∀ i ∈ S, readPoly d (e i) x = v i := by
  obtain ⟨T,inc,count⟩ := exists_superset_card_eq
    ((card_map (f:=e)).le.trans small) room
  let f : Fin d ≃ T := (Fintype.equivFinOfCardEq (by simpa using count)).symm
  let a : Fin d ↪ L := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ T))
  let M := Matrix.vandermonde (fun i => a i)
  have inv : IsUnit M.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr a.injective)
  let w := Function.extend e v (fun _ => 0)
  let z := fun i => w (a i)
  let x := M⁻¹.mulVec z
  have eq : M.mulVec x = z := by
    unfold x
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv M inv,Matrix.one_mulVec]
  refine ⟨x,?_⟩
  intro i hi
  obtain ⟨j,hj⟩ := f.surjective ⟨e i,inc (mem_map.mpr ⟨i,hi,rfl⟩)⟩
  have h : a j = e i := congrArg Subtype.val hj
  rw [←h]
  exact (congrFun eq j).trans (show w (a j)=_ by rw [h];exact e.injective.extend_apply _ _ _)

variable [Algebra K L]

abbrev Space (K L : Type) (r c d : ℕ) :=
  ((Fin d → L) × (Fin d → L)) × (Fin ((r-1)*(2*c*d)+1) → K)

def project [Fintype Y] (e : Y ↪ L) (θ : L →ₗ[K] K) (r c d : ℕ) :
    Space K L r c d →ₗ[K] Ambient 0 K Y r where
  toFun x := (fun y => (θ (readPoly d (e y) x.1.1), θ (readPoly d (e y) x.1.2)),0)
  map_add' x y := by ext <;> simp
  map_smul' t x := by ext <;> simp

def Prescribes [Fintype Y] (e : Y ↪ L) (θ : L →ₗ[K] K) (r c d : ℕ) :=
  ∀ S : Finset Y, S.card ≤ d → ∀ v : Y → K × K, ∃ z, ∀ i ∈ S,
    (project e θ r c d z).1 i = v i

theorem available [Fintype L] [Fintype Y] (e : Y ↪ L) (room : d ≤ Fintype.card L)
    (r c : ℕ) : ∃ θ : L →ₗ[K] K, Prescribes e θ r c d := by
  let a := Algebra.linearMap K L
  obtain ⟨θ,hθ⟩ := LinearMap.exists_leftInverse_of_injective a
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  have left (t : K) : θ (a t) = t := LinearMap.congr_fun hθ t
  refine ⟨θ,?_⟩
  intro S small v
  obtain ⟨x,p⟩ := evaluate e S small room (fun i => a (v i).1)
  obtain ⟨y,q⟩ := evaluate e S small room (fun i => a (v i).2)
  exact ⟨((x,y),0),fun i hi => by simp [project,p i hi,q i hi,left]⟩

end
end Astra.Hamming.LocalPlanes
