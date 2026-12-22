import V88.DemandPick
import Mathlib.LinearAlgebra.Pi

/-! Color repeated column requests into independent lists. We use the
linear representatives theorem in a direct sum over the colors. -/
namespace V88.Demand
open Finset Module
noncomputable section

variable (K : Type) [Field K] {V ι : Type} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (v : ι → V) (m : ℕ)

def columns (s : Finset ι) := space K (fun i => {v i}) s

def options (i : ι) : Set (Fin m → V) :=
  Set.range fun c : Fin m => (Pi.single c (v i) : Fin m → V)

omit [FiniteDimensional K V] in
lemma spread (s : Finset ι) (c : Fin m) (x : columns K v s) :
    (Pi.single c x.val : Fin m → V) ∈ space K (options v m) s := by
  let L : V →ₗ[K] (Fin m → V) := LinearMap.single K (fun _ => V) c
  have he : columns K v s ≤ (space K (options v m) s).comap L := by
    refine space_le K fun i hi z hz => ?_
    have e : z = v i := hz
    subst z
    apply Submodule.mem_comap.mpr
    exact in_space K hi (show L (v i) ∈ options v m i from ⟨c,rfl⟩)
  exact Submodule.mem_comap.mp (he x.property)

theorem direct_rank (s : Finset ι) :
    m * finrank K (columns K v s) ≤ finrank K (space K (options v m) s) := by
  let F : (Fin m → columns K v s) →ₗ[K] (Fin m → V) :=
    { toFun := fun x j => (x j).val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have him (x : Fin m → columns K v s) : F x ∈ space K (options v m) s := by
    rw [← Finset.univ_sum_single (F x)]
    exact Submodule.sum_mem _ (fun j _ => spread K v m s j (x j))
  let G := F.codRestrict (space K (options v m) s) him
  have hi : Function.Injective G := by
    intro x y he
    have e := congrArg Subtype.val he
    funext j
    exact Subtype.ext (congrFun e j)
  have he := LinearMap.finrank_le_finrank_of_injective (f := G) hi
  rw [Module.finrank_pi_fintype] at he
  simpa using he

variable [Fintype ι]

theorem color (h : ∀ s : Finset ι, s.card ≤ m * finrank K (columns K v s)) :
    ∃ c : ι → Fin m, ∀ j, LinearIndependent K (fun i : {i // c i = j} => v i) := by
  classical
  have hr : full K (options v m) := fun s => (h s).trans (direct_rank K v m s)
  obtain ⟨b,hb,hb'⟩ := rado K hr
  choose c hc using (fun i => show ∃ j, (Pi.single j (v i) : Fin m → V) = b i from hb i)
  refine ⟨c,fun j => ?_⟩
  let f : {i // c i = j} → ι := Subtype.val
  have e : (LinearMap.single K (fun _ => V) j) ∘ (fun i : {i // c i = j} => v i) =
      b ∘ f := by
    funext i
    simpa [f,i.property] using hc i.val
  apply LinearIndependent.of_comp (LinearMap.single K (fun _ => V) j)
  rw [e]
  exact hb'.comp _ Subtype.val_injective

end
end V88.Demand
