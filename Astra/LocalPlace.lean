/-
The marks and rank estimates adapt Guillaume Baud (@Norm90732),
Green40.green_40.f_eq_one_for_all.lean, Apache-2.0. See NOTICE.md.
-/
module

public import Astra.LocalRank

/-!
# A compressed linear representation for simultaneous sphere colors
-/
@[expose] public section

namespace Astra.Hamming.LocalPlanes
open Finset Green40Record Green40Record.RFSpread
open scoped Classical
noncomputable section

variable {m r d c n : ℕ} {Y K L E : Type} [Field K] [Field L]

open Green40Leaders Green40Record.RFChar
theorem place {j : ℕ} [Algebra K L] [Fintype K] [Fintype L]
    [AddCommGroup Y] [Fintype Y] {T₀ : Finset (Finset (Fin m))}
    (ord : Fintype.card L = Fintype.card K^c)
    (points : Fintype.card Y ≤ Fintype.card L)
    (room : j*m^(j-1) ≤ d) (width : d ≤ Fintype.card L)
    (cp : 0 < c) (dp : 0 < d)
    (jp : 1 ≤ j) (large : j ≤ Fintype.card K) (big : 3*n+1 ≤ Fintype.card K)
    {u : Fin m → Y} {B : Finset Y} {P : Y → Finset (Finset (Fin m))}
    (few : n*B.card ≤ Fintype.card Y)
    (hP : ∀ y ∉ B, (P y).card = Fintype.card K ∧
      (∀ A ∈ P y, A.card = j ∧ total u A = y ∧ A ∈ T₀) ∧
      (P y : Set (Finset (Fin m))).PairwiseDisjoint id) :
    ∃ w : Fin m × (Fin (2*c*d) → K) → Y × Space K L j c d,
      n*(expanded T₀ w)ᶜ.card ≤ 2*Fintype.card (Y × Space K L j c d) := by
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le points
  obtain ⟨θ,pres⟩ := available (K:=K) ι width j c
  let E := ↥(Bᶜ) × K
  let head := fun e : E => e.1.val
  let slope := fun e : E => e.2
  obtain ⟨s,sum,valid,inj,sep,uniq⟩ := head_family K hP
  let t := 2*c*d
  let T := piece ι θ c d head slope s
  have full (e : E) : Fintype.card K^(j*t) ≤
      Fintype.card (⨆ a, T (s e a) : Submodule K (Space K L j c d)) := by
    unfold T
    rw [span jp pres u sum room inj sep uniq,sliceCard pres ord jp dp]
  obtain ⟨f,bound⟩ := rank_average T s t (pieceCard ι θ c d head slope s) full large
  let S := univ.filter fun e => Function.Injective (rankMix T (s e) f)
  let w : Fin m × (Fin (2*c*d) → K) → Y × Space K L j c d :=
    fun p => (u p.1,(f p.1 p.2).val)
  have hit : ∀ e ∈ S, ∀ z ∈ patch ι θ j c d (head e) (slope e), (head e,z) ∈ expanded T₀ w := by
    intro e he z hz
    obtain ⟨x,hx⟩ := sliceHit pres ord jp dp (head:=head) (slope:=slope) (s:=s) (f:=f)
      (mem_filter.mp he).2 (mem_filter.mp hz).2.1
    let v := Function.extend (s e) x (fun _ => 0)
    refine mem_expanded.mpr ⟨univ.map (s e), valid e, v, ?_⟩
    rw [sum_map]
    simp only [v,(s e).injective.extend_apply]
    apply Prod.ext
    · rw [Prod.fst_sum]
      exact sum e
    · rw [Prod.snd_sum]
      exact hx
  have count := countPatches pres ord jp dp cp head slope inj S (expanded T₀ w) hit
  refine ⟨w,?_⟩
  rw [Fintype.card_prod,spaceCard ord jp]
  refine mark_error big (by positivity) (card_le_univ B) few ?_ ?_ bound count
  · rw [Fintype.card_prod,Fintype.card_coe,card_compl]
  · unfold S
    rw [card_filter_add_card_filter_not,card_univ]


end
end Astra.Hamming.LocalPlanes
