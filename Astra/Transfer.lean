/-
The syndrome and indicator argument adapt Guillaume Baud (@Norm90732),
Green40.green_40.f_eq_one_for_all.lean, Apache-2.0. See NOTICE.md.
-/
module

public import Astra.Tagged

/-!
# Transferring an additive template to a binary cover

A single shift is chosen after all exceptional syndromes have been dealt
with. No full-rank assumption on the check map is needed.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

abbrev Word (n : ℕ) := Fin n → ZMod 2

def Exact (r : ℕ) {n : ℕ} (C : Finset (Word n)) : Prop :=
  ∀ x : Word n, ∃ y ∈ C, hammingDist x y = r

def Covers (r : ℕ) {n : ℕ} (C : Finset (Word n)) : Prop :=
  ∀ x : Word n, ∃ y ∈ C, hammingDist x y ≤ r

variable {n r : ℕ} {I G : Type} [AddCommGroup G]

theorem Exact.covers {C : Finset (Word n)} (h : Exact r C) : Covers r C := by
  intro x
  obtain ⟨y,hy,e⟩ := h x
  exact ⟨y,hy,e.le⟩

theorem wordCard (n : ℕ) : Fintype.card (Word n) = 2^n := by
  simp [Word,ZMod.card]

theorem cheapShift {X : Type} [Fintype X] [Fintype G] (f : X → G) (T : Finset G) :
    ∃ w : G, (univ.filter fun x => f x - w ∈ T).card * Fintype.card G ≤
      Fintype.card X * T.card := by
  let c := fun w : G => (univ.filter fun x => f x - w ∈ T).card
  have one (x : X) : (∑ w : G, if f x - w ∈ T then 1 else 0 : ℕ) = T.card := by
    calc
      _ = ∑ g : G, if g ∈ T then 1 else 0 :=
        (Equiv.subLeft (f x)).sum_comp (fun g => if g ∈ T then (1:ℕ) else 0)
      _ = _ := by simp
  have tot : ∑ w, c w = Fintype.card X * T.card := by
    simp only [c,card_filter]
    rw [sum_comm]
    simp only [one,sum_const,card_univ,smul_eq_mul]
  have avg : ∑ w, c w * Fintype.card G ≤ ∑ _w : G, Fintype.card X * T.card := by
    rw [←sum_mul,tot,sum_const,card_univ,smul_eq_mul,mul_comm]
  obtain ⟨w,_,hw⟩ := exists_le_of_sum_le univ_nonempty avg
  exact ⟨w,hw⟩

variable [Module (ZMod 2) G]

def syndrome (column : Fin n → G) : Word n →ₗ[ZMod 2] G :=
  ∑ i, (LinearMap.proj i).smulRight (column i)

theorem syndrome_apply (column : Fin n → G) (v : Word n) :
    syndrome column v = ∑ i, v i • column i := by
  simp [syndrome, LinearMap.sum_apply, LinearMap.smulRight_apply]

theorem flip (col : Fin n → G) (A : Finset (Fin n)) (x : Word n) :
    ∃ y, hammingDist x y = A.card ∧
      syndrome col y = syndrome col x - ∑ i ∈ A, col i := by
  let v : Word n := fun i => if i ∈ A then 1 else 0
  have hv : syndrome col v = ∑ i ∈ A, col i := by
    rw [syndrome_apply]
    simp [v,ite_smul]
  refine ⟨x-v,?_,by rw [map_sub,hv]⟩
  rw [hammingDist_comm,hammingDist_eq_hammingNorm,neg_add_eq_sub,sub_sub_cancel]
  simp [hammingNorm,v]

theorem transfer [Fintype I] [Fintype G] {c : I → G} {T : Finset G}
    (gen : Generates r c T ∅) (fit : Fintype.card I ≤ n) :
    ∃ C : Finset (Word n), Exact r C ∧ C.card * Fintype.card G ≤ 2^n * T.card := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=I) (β:=Fin n)
    (by rw [Fintype.card_fin];exact fit)
  let col := Function.extend f c (fun _ => 0)
  obtain ⟨w,hw⟩ := cheapShift (syndrome col) T
  rw [wordCard] at hw
  refine ⟨_,?_,hw⟩
  intro x
  obtain ⟨t,ht,A,sz,sum⟩ := gen (syndrome col x - w) (notMem_empty _)
  obtain ⟨y,dist,hy⟩ := flip col (A.map f) x
  refine ⟨y,mem_filter.mpr ⟨mem_univ _,?_⟩,by rw [dist,card_map,sz]⟩
  rw [hy,sum_map,sub_right_comm,←sum]
  simp only [col,f.injective.extend_apply,add_sub_cancel_right]
  exact ht

end
end Astra.Hamming
