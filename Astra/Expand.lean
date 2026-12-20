/-
Adapted from Guillaume Baud (@Norm90732), Green40.green_40.f_eq_one_for_all.lean.
Apache-2.0. See LICENSE-Baud and NOTICE.md for source and modifications.
-/
module

public import Astra.Planes

@[expose] public section

namespace Astra

/- Index the chosen disjoint supports at each good head by slopes.
The embeddings remember the actual positions and their exact sum.
A family is distinguishable both by head/slope and by its support. -/
namespace Green40Record.RFSpread
open Finset Green40Leaders
open scoped Classical
noncomputable section

theorem head_family (K : Type) [Fintype K] {Y : Type} [AddCommGroup Y] [Fintype Y]
    {j : ℕ} {I : Type} {T : Finset (Finset I)} {u : I → Y} {B : Finset Y} {P : Y → Finset (Finset I)}
    (hP : ∀ y ∉ B, (P y).card = Fintype.card K ∧
      (∀ A ∈ P y, A.card = j ∧ total u A = y ∧ A ∈ T) ∧
      (P y : Set (Finset I)).PairwiseDisjoint id) :
    ∃ s : ↥(Bᶜ) × K → Fin j ↪ I,
      (∀ e, ∑ a, u (s e a) = e.1.val) ∧
      (∀ e, univ.map (s e) ∈ T) ∧
      (∀ e f : ↥(Bᶜ) × K, e.1.val = f.1.val → e.2 = f.2 → e = f) ∧
      (∀ e f, e.1.val = f.1.val → ∀ a b, s e a = s f b → e = f) ∧
      (∀ e f, (∀ a, ∃ b, s e a = s f b) → e = f) := by
  let E := ↥(Bᶜ) × K
  let p (y : ↥(Bᶜ)) : K ≃ ↥(P y.val) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,(hP y.val (mem_compl.mp y.property)).1])
  let A := fun e : E => (p e.1 e.2).val
  have good (e : E) := hP e.1.val (mem_compl.mp e.1.property)
  have mem (e : E) : A e ∈ P e.1.val := (p e.1 e.2).property
  have size (e : E) : (A e).card = j := ((good e).2.1 _ (mem e)).1
  have head (e : E) : total u (A e) = e.1.val := ((good e).2.1 _ (mem e)).2.1
  let b (e : E) : Fin j ≃ ↥(A e) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,size])
  let s (e : E) : Fin j ↪ I := (b e).toEmbedding.trans (Function.Embedding.subtype _)
  have labels (e f : E) (h : e.1.val = f.1.val) (k : e.2 = f.2) : e = f :=
    Prod.ext (Subtype.ext h) k
  have same (e f : E) (h : e.1.val = f.1.val) (eq : A e = A f) : e = f := by
    obtain ⟨y,m⟩ := e
    obtain ⟨z,n⟩ := f
    have yz : y = z := Subtype.ext h
    subst z
    exact labels _ _ rfl ((p y).injective (Subtype.ext eq))
  refine ⟨s,?_,?_,labels,?_,?_⟩
  · intro e
    exact ((b e).sum_comp (fun i : ↥(A e) => u i.val)).trans
      (((A e).sum_attach u).trans (head e))
  · intro e
    have eq : univ.map (s e) = A e := by
      apply eq_of_subset_of_card_le
      · intro i hi
        obtain ⟨a,_,rfl⟩ := mem_map.mp hi
        exact (b e a).property
      · rw [card_map,card_univ,Fintype.card_fin,size]
    rw [eq]
    exact ((good e).2.1 _ (mem e)).2.2
  · intro e f h a c eq
    apply same e f h
    by_contra ne
    have fm : A f ∈ P e.1.val := h.symm ▸ mem f
    have clash : Disjoint (A e) (A f) := (good e).2.2 (mem e) fm ne
    exact disjoint_left.mp clash ((b e a).property) (show s e a ∈ A f by
      rw [eq]; exact (b f c).property)
  · intro e f incl
    have sub : A e ⊆ A f := by
      intro i hi
      obtain ⟨a,ea⟩ := (b e).surjective ⟨i,hi⟩
      obtain ⟨c,ec⟩ := incl a
      have eq : s e a = i := congrArg Subtype.val ea
      rw [←eq,ec]
      exact (b f c).property
    have eq := eq_of_subset_of_card_le sub ((size f).trans (size e).symm).le
    exact same e f ((head e).symm.trans ((congrArg (total u) eq).trans (head f))) eq

end
end Green40Record.RFSpread

namespace Green40Record.RFSpread
open Finset Green40Leaders RFChar
open scoped Classical
noncomputable section

/-- Sums over an allowed support, with one arbitrary copy chosen at each position. -/
def expanded {I W H : Type} [AddCommGroup H] [Fintype H]
    (T : Finset (Finset I)) (w : I × W → H) : Finset H :=
  univ.filter fun g => ∃ A ∈ T, ∃ v : I → W, (∑ i ∈ A, w (i, v i)) = g

theorem mem_expanded {I W H : Type} [AddCommGroup H] [Fintype H]
    {T : Finset (Finset I)} {w : I × W → H} {g : H} :
    g ∈ expanded T w ↔ ∃ A ∈ T, ∃ v : I → W, (∑ i ∈ A, w (i, v i)) = g := by
  simp only [expanded,mem_filter,mem_univ,true_and]

variable {j n : ℕ}

theorem place (l : ℕ) {I : Type} [Fintype I] {T₀ : Finset (Finset I)} (K : Type) [Field K] [Fintype K] {Y : Type} [AddCommGroup Y] [Fintype Y]
    (jp : 1 ≤ j) (large : j ≤ Fintype.card K) (big : 3*n+1 ≤ Fintype.card K)
    {u : I → Y} {B : Finset Y} {P : Y → Finset (Finset I)}
    (few : n*B.card ≤ Fintype.card Y)
    (hP : ∀ y ∉ B, (P y).card = Fintype.card K ∧
      (∀ A ∈ P y, A.card = j ∧ total u A = y ∧ A ∈ T₀) ∧
      (P y : Set (Finset I)).PairwiseDisjoint id) :
    ∃ w : I × (Fin (2*Fintype.card Y+l) → K) → Y × Ambient l K Y j,
      n*(expanded T₀ w)ᶜ.card ≤ 2*Fintype.card (Y × Ambient l K Y j) := by
  let E := ↥(Bᶜ) × K
  let head := fun e : E => e.1.val
  let slope := fun e : E => e.2
  obtain ⟨s,sum,valid,inj,sep,uniq⟩ := head_family K hP
  let t := 2*Fintype.card Y+l
  let T := U l head slope s
  have span (e : E) : Fintype.card K^(j*t) ≤
      Fintype.card (⨆ a, T (s e a) : Submodule K (Ambient l K Y j)) := by
    unfold T
    rw [span_U l (head:=head) (slope:=slope) (s:=s) jp inj sep uniq,card_cut l jp]
  obtain ⟨f,bound⟩ := rank_average T s t (card_U l head slope s) span large
  let S := univ.filter fun e => Function.Injective (rankMix T (s e) f)
  let w := columns l u head slope s f
  have hit : ∀ e ∈ S, ∀ z ∈ mark l j (head e) (slope e), (head e,z) ∈ expanded T₀ w := by
    intro e he z hz
    obtain ⟨x,hx⟩ := cut_hit l (head:=head) (slope:=slope) (s:=s) (f:=f) jp
      (mem_filter.mp he).2 ((mem_mark l).mp hz).1
    let v := Function.extend (s e) x (fun _ => 0)
    refine mem_expanded.mpr ⟨univ.map (s e), valid e, v, ?_⟩
    rw [sum_map]
    simp only [v,(s e).injective.extend_apply]
    apply Prod.ext
    · rw [Prod.fst_sum]
      exact sum e
    · rw [Prod.snd_sum]
      exact hx
  have count := mark_count l jp head slope inj S (expanded T₀ w) hit
  refine ⟨w,?_⟩
  rw [Fintype.card_prod,card_ambient l K Y jp]
  refine mark_error big (by have : 0 < Fintype.card Y := Fintype.card_pos
                            positivity) (card_le_univ B) few ?_ ?_ bound count
  · rw [Fintype.card_prod,Fintype.card_coe,card_compl]
  · unfold S
    rw [card_filter_add_card_filter_not,card_univ]

end
end Green40Record.RFSpread

end Astra
