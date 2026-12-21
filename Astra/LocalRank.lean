/-
The marks and rank estimates adapt Guillaume Baud (@Norm90732),
Green40.green_40.f_eq_one_for_all.lean, Apache-2.0. See NOTICE.md.
-/
module

public import Astra.LocalMark

/-!
# Transferring the rank estimate to compressed row planes
-/
@[expose] public section

namespace Astra.Hamming.LocalPlanes
open Finset Green40Record Green40Record.RFSpread
open scoped Classical
noncomputable section

variable {m r d c n : ℕ} {Y K L E : Type} [Field K] [Field L]

open Green40Record.RFChar
variable [Algebra K L] [Fintype L] [Fintype K] [Fintype Y]
  {ι : Y ↪ L} {θ : L →ₗ[K] K} {j : ℕ}

def tagged (ι : Y ↪ L) (θ : L →ₗ[K] K) (j c d : ℕ) (y : Y) (m : K) : Finset (Y × Space K L j c d) :=
  (patch ι θ j c d y m).image (fun z => (y,z))

theorem countPatches (pres : Prescribes ι θ j c d)
    (ord : Fintype.card L = Fintype.card K^c)
    (jp : 1 ≤ j) (dp : 0 < d) (cp : 0 < c) (head : E → Y) (slope : E → K)
    (inj : ∀ e f, head e = head f → slope e = slope f → e = f)
    (S : Finset E) (A : Finset (Y × Space K L j c d))
    (hit : ∀ e ∈ S, ∀ z ∈ patch ι θ j c d (head e) (slope e), (head e,z) ∈ A) :
    Aᶜ.card+S.card*((Fintype.card K-1)*Fintype.card K^(j*(2*c*d)-1)) ≤
      Fintype.card Y*Fintype.card K^(j*(2*c*d)+1) := by
  let p := fun e => tagged ι θ j c d (head e) (slope e)
  have dis : (S : Set E).PairwiseDisjoint p := by
    intro e _ f _ ne
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,h⟩ := mem_image.mp hy
    obtain ⟨hh,eq⟩ := Prod.mk.inj h
    rw [eq,hh] at hb
    exact disjoint_left.mp (patchDisjoint ι θ j c d _ (show slope e ≠ slope f from
      fun h => ne (inj _ _ hh.symm h))) ha hb
  have sub : S.biUnion p ⊆ A := by
    intro x hx
    obtain ⟨e,he,h⟩ := mem_biUnion.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact hit _ he _ hz
  have cards (e) : (p e).card =
      (Fintype.card K-1)*Fintype.card K^(j*(2*c*d)-1) :=
    (card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).trans (patchCard pres ord jp dp cp _ _)
  have size := card_le_card sub
  rw [card_biUnion dis] at size
  simp only [cards,sum_const,smul_eq_mul] at size
  refine (Nat.add_le_add_left size Aᶜ.card).trans_eq ?_
  rw [card_compl_add_card,Fintype.card_prod,spaceCard ord jp]

variable {head : E → Y} {slope : E → K} {s : E → Fin r ↪ Fin m}

theorem pieceCard (ι : Y ↪ L) (θ : L →ₗ[K] K) (c d : ℕ)
    (head : E → Y) (slope : E → K) (s : E → Fin r ↪ Fin m) (i : Fin m) :
    Fintype.card K ^ ((r-1)*(2*c*d)+1) ≤ Fintype.card (piece ι θ c d head slope s i) := by
  let f : (Fin ((r-1)*(2*c*d)+1) → K) → piece ι θ c d head slope s i :=
    fun z => ⟨(0,z),by
      change project ι θ r c d (0,z) ∈ U 0 head slope s i
      apply (mem_U 0).mpr
      intro _ _ _
      rw [mem_cut]
      simp [project]⟩
  have inj : Function.Injective f := fun _ _ h => congrArg (fun v => v.val.2) h
  have hh := Fintype.card_le_of_injective f inj
  rwa [Fintype.card_fun,Fintype.card_fin] at hh

abbrev draws (ι : Y ↪ L) (θ : L →ₗ[K] K) (c d : ℕ)
    (head : E → Y) (slope : E → K) (s : E → Fin r ↪ Fin m) :=
  RankTrial (piece ι θ c d head slope s) (2*c*d)

theorem sliceHit (pres : Prescribes ι θ r c d)
    (ord : Fintype.card L = Fintype.card K^c)
    (rp : 1 ≤ r) (dp : 0 < d) {f : draws ι θ c d head slope s} {e : E}
    (inj : Function.Injective (rankMix (piece ι θ c d head slope s) (s e) f))
    {z} (hz : z ∈ slice ι θ r c d (head e) (slope e)) :
    ∃ x, rankMix (piece ι θ c d head slope s) (s e) f x = z := by
  let W := slice ι θ r c d (head e) (slope e)
  let mix := rankMix (piece ι θ c d head slope s) (s e) f
  have lands (x) : mix x ∈ W := by
    change (∑ a, (f (s e a) (x a)).val) ∈ W
    exact W.sum_mem (fun a _ => (mem_U 0).mp (f (s e a) (x a)).property e a rfl)
  let g := fun x => (⟨mix x,lands x⟩ : W)
  have bij : Function.Bijective g := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun _ _ h => inj (congrArg Subtype.val h),?_⟩
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,←pow_mul,
      mul_comm (2*c*d),sliceCard pres ord rp dp]
  obtain ⟨x,hx⟩ := bij.surjective ⟨z,hz⟩
  exact ⟨x,congrArg Subtype.val hx⟩

end
end Astra.Hamming.LocalPlanes
