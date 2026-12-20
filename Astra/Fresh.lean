module

public import Astra.Parameters

/-!
# Many available labels after using some columns

Fix only the column labels in the head group. Baud's collision average
gives a list of supports with distinct sums. For each row, forbid the
positions used by its current matching. The available target labels
still occupy almost as many points as there are original supports.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Green40Leaders Green40Record
open scoped Classical
noncomputable section

variable {m s r q u : ℕ} {Y : Type} [AddCommGroup Y]

/-- Classify available supports by distinct *column sums*. -/
theorem distinctSums (Y : Type) [AddCommGroup Y] [Fintype Y] (m r : ℕ) :
    ∃ (c : Fin m → Y) (F : Finset (Finset (Fin m))) (e : ℕ),
      (∀ A ∈ F, A.card = r) ∧ Set.InjOn (total c) F ∧
      m.choose r ≤ F.card + e ∧ Fintype.card Y * e ≤ (m.choose r)^2 := by
  let T := (univ : Finset (Fin m)).powersetCard r
  have sz : T.card = m.choose r := by simp [T]
  obtain ⟨c,h⟩ := Head.average Y T 0
  let D := Head.ties T.offDiag c
  let F := T \ D.image Prod.fst
  refine ⟨c,F,D.card,fun _ ha => (mem_powersetCard.mp (mem_sdiff.mp ha).1).2,?_,?_,?_⟩
  · intro A ha B hb eq
    by_contra ne
    exact (mem_sdiff.mp ha).2 (mem_image.mpr ⟨(A,B),mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨(mem_sdiff.mp ha).1,(mem_sdiff.mp hb).1,ne⟩,eq⟩,rfl⟩)
  · rw [←sz]
    exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_image_le F.card)
  · apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=Y))
    simpa only [D,mul_zero,zero_mul,add_zero,sz,pow_two,←mul_assoc] using h

/-- Count candidate supports lost by excluding U. -/
theorem avoidLoss {F : Finset (Finset (Fin m))}
    (sz : ∀ A ∈ F, A.card = r) (U : Finset (Fin m)) :
    F.card ≤ (F.filter fun A => Disjoint A U).card + U.card*(m-1).choose (r-1) := by
  rw [←card_filter_add_card_filter_not (s:=F) (fun A => Disjoint A U)]
  apply Nat.add_le_add_left
  let through (i : Fin m) :=
    ((univ.erase i).powersetCard (r-1)).image (fun B => insert i B)
  have sub : (F.filter fun A => ¬ Disjoint A U) ⊆ U.biUnion through := by
    intro A ha
    obtain ⟨am,h⟩ := mem_filter.mp ha
    obtain ⟨i,ai,ui⟩ := not_disjoint_iff.mp h
    refine mem_biUnion.mpr ⟨i,ui,mem_image.mpr ⟨A.erase i,
      mem_powersetCard.mpr ⟨erase_subset_erase _ (subset_univ _),?_⟩,insert_erase ai⟩⟩
    rw [card_erase_of_mem ai,sz A am]
  apply (card_le_card sub).trans
  apply card_biUnion_le_card_mul
  intro i _
  apply card_image_le.trans
  rw [card_powersetCard,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

def used (P : Finset (Finset (Fin m ⊕ Fin s))) : Finset (Fin m) :=
  univ.filter fun i => Sum.inl i ∈ P.biUnion id

theorem usedBound {P : Finset (Finset (Fin m ⊕ Fin s))}
    (size : P.card ≤ q) (valid : ∀ A ∈ P, A ∈ edges m s r) :
    (used P).card ≤ q*(r+1) := by
  have sub : (used P).card ≤ (P.biUnion id).card :=
    card_le_card_of_injOn Sum.inl (fun _ h => (mem_filter.mp h).2)
      (Function.Embedding.inl.injective.injOn)
  exact sub.trans ((card_biUnion_le_card_mul P id (r+1)
    (fun A ha => (edgeSize A (valid A ha)).le)).trans (Nat.mul_le_mul_right _ size))

def choices (c : Fin m → Y) (F : Finset (Finset (Fin m)))
    (y : Y) (P : Finset (Finset (Fin m ⊕ Fin s))) : Finset Y :=
  (F.filter fun A => Disjoint A (used P)).image (fun A => y - total c A)

theorem choicesBound [Fintype Y] {c : Fin m → Y} {F : Finset (Finset (Fin m))}
    {e : ℕ} (sz : ∀ A ∈ F, A.card = r) (inj : Set.InjOn (total c) F)
    (loss : m.choose r ≤ F.card + e) (mean : Fintype.card Y * e ≤ (m.choose r)^2)
    (rp : 1 ≤ r) (mp : 0 < m)
    (room : m*m.choose r ≤ 4*(q*Fintype.card Y))
    (long : 4*u*(4+(r+1)*r)*q ≤ m)
    (y : Y) {P : Finset (Finset (Fin m ⊕ Fin s))}
    (size : P.card ≤ q) (valid : ∀ A ∈ P, A ∈ edges m s r) :
    4*u*m.choose r ≤ 4*u*(choices c F y P).card + m.choose r := by
  let M := m.choose r
  have paid : m*e ≤ 4*q*M := by
    by_cases zero : M = 0
    · have h : e = 0 := by
        have h1 : 1*e ≤ Fintype.card Y*e := Nat.mul_le_mul_right _ Fintype.card_pos
        have h2 : Fintype.card Y*e ≤ M^2 := mean
        rw [zero] at h2
        simpa using h1.trans h2
      simp [h]
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero zero)
    calc
      _ = (m*M)*e := by ring
      _ ≤ 4*(q*Fintype.card Y)*e := Nat.mul_le_mul_right _ room
      _ = 4*q*(Fintype.card Y*e) := by ring
      _ ≤ 4*q*M^2 := Nat.mul_le_mul_left _ mean
      _ = _ := by ring
  have many : F.card ≤ (choices c F y P).card + q*(r+1)*(m-1).choose (r-1) := by
    unfold choices
    rw [card_image_of_injOn (by
      intro A ha B hb eq
      exact inj (mem_filter.mp ha).1 (mem_filter.mp hb).1 (sub_right_inj.mp eq))]
    exact (avoidLoss sz _).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (usedBound size valid)) _)
  let W := (m-1).choose (r-1)
  have pair : m*W = M*r := RFSpread.pair_eq rp mp
  have small : 4*u*(q*(r+1)*W + e) ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ mp
    calc
      _ = 4*u*(q*(r+1)*(m*W) + m*e) := by ring
      _ ≤ 4*u*(q*(r+1)*(M*r) + 4*q*M) := by rw [pair];gcongr
      _ = 4*u*(4+(r+1)*r)*q*M := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ long
  have hh : M ≤ (choices c F y P).card + (q*(r+1)*W + e) :=
    loss.trans ((Nat.add_le_add_right many _).trans_eq (add_assoc _ _ _))
  apply (Nat.mul_le_mul_left (4*u) hh).trans
  rw [mul_add]
  exact Nat.add_le_add_left small _

end
end Astra.Hamming
