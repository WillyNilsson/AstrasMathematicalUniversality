module

public import Astra.TailGaps

/-!
# Accounting for a partner in a different tail slice

When the partner differs in one core coordinate and one tail
coordinate, look at its missing pairs along the changed tail coordinate.
For a fixed partner and tail coordinate there can be only one such
starting center. Thus each ordered missing pair is used at most once.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {I : Finset (Fin n)} {C H : Finset (Word n)}
  {x y z : Word n} {i j : Fin n}

def FromCore (I : Finset (Fin n)) (x y : Word n) : Prop :=
  ∃ k ∈ I, toggle x k=y

def debit (I : Finset (Fin n)) (C H : Finset (Word n)) (y : Word n) : ℕ :=
  ∑ z ∈ C, ∑ i ∈ Iᶜ, if FromCore I (toggle z i) y then gapRow I H z i else 0

theorem CoreClass.uniq (h : CoreClass I H) (hy : y ∈ H) (hz : z ∈ H)
    (a : FromCore I x y) (b : FromCore I x z) : y=z := by
  obtain ⟨i,hi,rfl⟩ := a
  obtain ⟨j,hj,rfl⟩ := b
  have one := h x
  rw [stepsOn_eq] at one
  unfold bit at one
  have e : (I.filter fun k => toggle x k ∈ H).card=1 := by rw [card_filter];exact one
  obtain ⟨k,eq⟩ := card_eq_one.mp e
  have u : i ∈ I.filter (fun k => toggle x k ∈ H) := mem_filter.mpr ⟨hi,hy⟩
  have v : j ∈ I.filter (fun k => toggle x k ∈ H) := mem_filter.mpr ⟨hj,hz⟩
  rw [eq,mem_singleton] at u v
  rw [u,v]

theorem debitSum (h : CoreClass I H) (sub : C ⊆ H) :
    ∑ y ∈ C, debit I C H y ≤ ∑ z ∈ C, gaps I H z := by
  unfold debit
  rw [sum_comm]
  apply sum_le_sum
  intro z _
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  have small : (C.filter (FromCore I (toggle z i))).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ma,u⟩ := mem_filter.mp ha
    obtain ⟨mb,v⟩ := mem_filter.mp hb
    exact h.uniq (sub ma) (sub mb) u v
  rw [←sum_filter,sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ small).trans_eq (one_mul _)

theorem debitRow (hi : i ∈ Iᶜ) (hj : j ∈ I) (mem : z ∈ C)
    (eq : toggle (toggle y i) j=z) :
    gapRow I H z i ≤ debit I C H y := by
  have p : FromCore I (toggle z i) y := by
    refine ⟨j,hj,?_⟩
    rw [←eq,togglesCommute (toggle y i),toggleTwice,toggleTwice]
  unfold debit
  apply le_trans _ (single_le_sum (f:=fun z => ∑ i ∈ Iᶜ,
    if FromCore I (toggle z i) y then gapRow I H z i else 0) (fun _ _ => Nat.zero_le _) mem)
  have e := single_le_sum (f:=fun i => if FromCore I (toggle z i) y then gapRow I H z i else 0)
    (s:=Iᶜ) (fun _ _ => Nat.zero_le _) hi
  rw [ite_eq_left p] at e
  exact e

theorem outsidePair (h : CoreClass I H) (mem : y ∈ H) (other : z ∈ H)
    (diff : hammingDist y z=2) : ∃ i ∈ Iᶜ, ∃ j, i ≠ j ∧ toggle (toggle y i) j=z := by
  obtain ⟨i,j,ne,eq⟩ := twoToggles diff
  by_cases a : i ∈ I
  · have off : j ∉ I := by
      intro b
      have u := h.uniq mem other (x:=toggle y i) ⟨i,a,toggleTwice _ _⟩ ⟨j,b,eq⟩
      simp [u] at diff
    exact ⟨j,mem_compl.mpr off,i,ne.symm,by rw [togglesCommute];exact eq⟩
  · exact ⟨i,mem_compl.mpr a,j,ne,eq⟩

theorem partnerCharge (h : CoreClass I H) (sub : C ⊆ H) (cov : Exact 2 C)
    (mem : y ∈ C) :
    3*Iᶜ.card ≤ 3+gaps I H y+2*(doubleHits C H y).card+debit I C H y := by
  obtain ⟨z,hz,d⟩ := cov y
  obtain ⟨i,hi,j,ne,eq⟩ := outsidePair h (sub mem) (sub hz) d
  have cost := sharedLists (H:=H) ne eq hz
  have left := gapRowSize h y i
  have right := gapRowSize h y j
  by_cases a : j ∈ I
  · have b := gapRowSize h z i
    have e : toggle z i = toggle y j := by rw [←eq,togglesCommute y,toggleTwice]
    rw [e] at b
    have low : 2 ≤ stepsOn univ (bit H) (toggle y j) := by
      rw [←seenSize]
      have yz : y ≠ z := by intro same;simp [same] at d
      have inside : ({y,z} : Finset (Word n)) ⊆ seenIn (toggle y j) H := by
        apply insert_subset (mem_filter.mpr ⟨sub mem,toggleDist _ _⟩)
        exact singleton_subset_iff.mpr (mem_filter.mpr ⟨sub hz,by rw [←e,toggleDist]⟩)
      simpa only [card_pair yz] using card_le_card inside
    have paid := debitRow (H:=H) hi a hz eq
    have half := gapSingle (sub mem) hi
    omega
  · have pair := gapPair (sub mem) hi (mem_compl.mpr a) ne (by rw [eq];exact sub hz)
    omega

end
end Astra.Hamming
