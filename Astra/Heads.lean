/-
Adapted from Guillaume Baud (@Norm90732), Green40.green_40.f_eq_one_for_all.lean.
Apache-2.0. See LICENSE-Baud and NOTICE.md for source and modifications.
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Card
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

namespace Astra

namespace Green40Leaders
open Finset
variable {G : Type*} [AddCommGroup G]

def total {I : Type*} (tag : I → G) (S : Finset I) : G := ∑ i ∈ S, tag i
end Green40Leaders
namespace Green40Record.Head
open Finset Green40Leaders
open scoped Classical
noncomputable section

variable {I H : Type} [Fintype I] [AddCommGroup H] [Fintype H]
  {A B : Finset I} {T : Finset (Finset I)} {X : Finset (Finset I × Finset I)}
  {j q R g : ℕ} {u : I → H}

def ties (X : Finset (Finset I × Finset I)) (u : I → H) :=
  X.filter fun p => total u p.1 = total u p.2

theorem one_collision (H : Type) [AddCommGroup H] [Fintype H] {i : I}
    (ha : i ∈ A) (hb : i ∉ B) :
    Fintype.card H * (univ.filter fun u : I → H => total u A = total u B).card ≤
      Fintype.card (I → H) := by
  let D := univ.filter fun u : I → H => total u A = total u B
  let f := fun p : H × ↥D => Function.update p.2.val i p.1
  have inj : Function.Injective f := by
    rintro ⟨a,⟨u,hu⟩⟩ ⟨b,⟨v,hv⟩⟩ eq
    have off (k : I) (hk : k ≠ i) : u k = v k := by
      simpa [f,hk] using congrFun eq k
    have eb : total u B = total v B :=
      sum_congr rfl (fun k hk => off k (by rintro rfl; contradiction))
    have ea : total u A = total v A := (mem_filter.mp hu).2.trans
      (eb.trans (mem_filter.mp hv).2.symm)
    have erase : (∑ k ∈ A.erase i, u k) = ∑ k ∈ A.erase i, v k :=
      sum_congr rfl (fun k hk => off k (mem_erase.mp hk).1)
    have same : u i = v i := by
      apply add_left_cancel (a:=∑ k ∈ A.erase i,u k)
      rw [sum_erase_add _ _ ha,erase,sum_erase_add _ _ ha]
      exact ea
    refine Prod.ext (by simpa [f] using congrFun eq i) (Subtype.ext ?_)
    funext k
    by_cases e : k = i
    · exact e.symm ▸ same
    · exact off k e
  simpa only [D,Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f inj

theorem collision (H : Type) [AddCommGroup H] [Fintype H] (ne : A ≠ B) :
    Fintype.card H * (univ.filter fun u : I → H => total u A = total u B).card ≤
      Fintype.card (I → H) := by
  by_cases ab : A ⊆ B
  · obtain ⟨i,ib,ia⟩ := not_subset.mp (show ¬B ⊆ A from fun ba => ne (Subset.antisymm ab ba))
    simpa only [eq_comm] using one_collision H ib ia
  · obtain ⟨i,ia,ib⟩ := not_subset.mp ab
    exact one_collision H ia ib

theorem mean_ties (H : Type) [AddCommGroup H] [Fintype H]
    (ne : ∀ p ∈ X, p.1 ≠ p.2) :
    Fintype.card H * (∑ u : I → H, (ties X u).card) ≤ Fintype.card (I → H)*X.card := by
  have swap : (∑ u : I → H, (ties X u).card) =
      ∑ p ∈ X, (univ.filter fun u : I → H => total u p.1 = total u p.2).card := by
    simp only [ties,card_filter]
    rw [sum_comm]
  rw [swap,mul_sum]
  apply (sum_le_sum (fun p hp => collision H (ne p hp))).trans
  simp [mul_comm]

end
end Green40Record.Head

/- Deleting rows that meet a competing row costs no more than the
number of ordered intersecting pairs. -/
namespace Green40Record.Head
open Finset Green40Leaders
open scoped Classical
noncomputable section

variable {I H : Type} [Fintype I] [AddCommGroup H] [Fintype H]
  {A B : Finset I} {T : Finset (Finset I)} {X : Finset (Finset I × Finset I)}
  {j q R g : ℕ} {u : I → H}

def crowd (T : Finset (Finset I)) :=
  T.offDiag.filter fun p => ¬Disjoint p.1 p.2

def thin (T : Finset (Finset I)) := T \ (crowd T).image Prod.fst

omit [Fintype I] in
theorem mem_crowd {A B : Finset I} :
    (A,B) ∈ crowd T ↔ A ∈ T ∧ B ∈ T ∧ A ≠ B ∧ ¬Disjoint A B := by
  rw [crowd,mem_filter,mem_offDiag]
  tauto

omit [Fintype I] in
theorem thin_loss (T : Finset (Finset I)) :
    T.card ≤ (thin T).card + (crowd T).card := by
  have eq : (crowd T).image Prod.fst ⊆ T := by
    intro A ha
    obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp ha
    exact (mem_crowd.mp h).1
  exact (card_sdiff_add_card_eq_card eq).symm.trans_le (Nat.add_le_add_left card_image_le _)

omit [Fintype I] in
theorem thin_disjoint (T : Finset (Finset I)) : (thin T : Set (Finset I)).PairwiseDisjoint id := by
  intro A ha B hb ne
  by_contra clash
  exact (mem_sdiff.mp ha).2 (mem_image.mpr ⟨(A,B),mem_crowd.mpr
    ⟨(mem_sdiff.mp ha).1,(mem_sdiff.mp hb).1,ne,clash⟩,rfl⟩)

theorem crowd_count (I : Type) [Fintype I] (j : ℕ) :
    (crowd ((univ : Finset I).powersetCard j)).card ≤
      (Fintype.card I).choose j * j * (Fintype.card I-1).choose (j-1) := by
  let T := (univ : Finset I).powersetCard j
  let pairs := fun A : Finset I => fun i : I =>
    ((univ.erase i).powersetCard (j-1)).image (fun B => (A,insert i B))
  have each (A : Finset I) (i : I) :
      (pairs A i).card ≤ (Fintype.card I-1).choose (j-1) := by
    apply card_image_le.trans
    rw [card_powersetCard,card_erase_of_mem (mem_univ _),card_univ]
  have sub : crowd T ⊆ T.biUnion (fun A => A.biUnion (pairs A)) := by
    rintro ⟨A,B⟩ h
    obtain ⟨a,b,_,meet⟩ := mem_crowd.mp h
    obtain ⟨i,ia,ib⟩ := not_disjoint_iff.mp meet
    refine mem_biUnion.mpr ⟨A,a,mem_biUnion.mpr ⟨i,ia,
      mem_image.mpr ⟨B.erase i,mem_powersetCard.mpr ⟨erase_subset_erase _ (subset_univ _),?_⟩,
        by rw [insert_erase ib]⟩⟩⟩
    rw [card_erase_of_mem ib,(mem_powersetCard.mp b).2]
  apply (card_le_card sub).trans
  rw [mul_assoc,show (Fintype.card I).choose j = T.card by
    unfold T; rw [card_powersetCard,card_univ]]
  apply card_biUnion_le_card_mul
  intro A ha
  rw [←(mem_powersetCard.mp ha).2]
  apply card_biUnion_le_card_mul
  intro i _
  rw [(mem_powersetCard.mp ha).2]
  exact each A i

end
end Green40Record.Head

/- One choice of all labels simultaneously controls total square
load and actual intersections. No independence between those two
statistics is assumed. -/
namespace Green40Record.Head
open Finset Green40Leaders
open scoped Classical
noncomputable section

variable {I H : Type} [Fintype I] [AddCommGroup H] [Fintype H]
  {A B : Finset I} {T : Finset (Finset I)} {X : Finset (Finset I × Finset I)}
  {j q R g : ℕ} {u : I → H}

def row (u : I → H) (T : Finset (Finset I)) (y : H) := T.filter fun A => total u A = y

omit [Fintype I] in
theorem row_sum (u : I → H) (T : Finset (Finset I)) :
    ∑ y : H, (row u T y).card = T.card :=
  (card_eq_sum_card_fiberwise (s:=T) (t:=univ) (f:=total u) (fun _ _ => mem_univ _)).symm

omit [Fintype I] in
theorem square_sum (u : I → H) (T : Finset (Finset I)) :
    ∑ y : H, (row u T y).card^2 = (ties T.offDiag u).card + T.card := by
  have eq (y : H) :
      ((ties T.offDiag u).filter fun p => total u p.1 = y) = (row u T y).offDiag := by
    ext ⟨A,B⟩
    simp only [ties,mem_filter,mem_offDiag,row]
    constructor
    · rintro ⟨⟨⟨a,b,n⟩,eq⟩,f⟩
      exact ⟨⟨a,f⟩,⟨b,eq.symm.trans f⟩,n⟩
    · rintro ⟨⟨a,f⟩,⟨b,g⟩,n⟩
      exact ⟨⟨⟨a,b,n⟩,f.trans g.symm⟩,f⟩
  rw [card_eq_sum_card_fiberwise (s:=ties T.offDiag u) (t:=univ)
      (f:=fun p => total u p.1) (fun _ _ => mem_univ _),←row_sum u T,←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [eq,offDiag_card,pow_two]
  exact (Nat.sub_add_cancel (Nat.le_mul_self _)).symm

omit [Fintype I] in
theorem crowd_sum (u : I → H) (T : Finset (Finset I)) :
    ∑ y : H, (crowd (row u T y)).card = (ties (crowd T) u).card := by
  rw [card_eq_sum_card_fiberwise (s:=ties (crowd T) u) (t:=univ)
      (f:=fun p => total u p.1) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro y _
  apply congrArg Finset.card
  ext ⟨A,B⟩
  simp only [ties,mem_filter,mem_crowd,row]
  constructor
  · rintro ⟨⟨a,f⟩,⟨b,g⟩,n,h⟩
    exact ⟨⟨⟨a,b,n,h⟩,f.trans g.symm⟩,f⟩
  · rintro ⟨⟨⟨a,b,n,h⟩,eq⟩,f⟩
    exact ⟨⟨a,f⟩,⟨b,eq.symm.trans f⟩,n,h⟩

theorem average (H : Type) [AddCommGroup H] [Fintype H] (T : Finset (Finset I)) (g : ℕ) :
    ∃ u : I → H,
      (Fintype.card H)^2 * (ties T.offDiag u).card +
      2*Fintype.card H*g * (ties (crowd T) u).card ≤
      Fintype.card H*T.card^2 + 2*g*(crowd T).card := by
  let Q := Fintype.card H
  let f := fun u : I → H => Q^2 * (ties T.offDiag u).card + 2*Q*g * (ties (crowd T) u).card
  have first := mean_ties H (X:=T.offDiag) fun _ h => (mem_offDiag.mp h).2.2
  have second := mean_ties H (X:=crowd T) fun _ h => (mem_offDiag.mp (mem_filter.mp h).1).2.2
  have cmp : T.offDiag.card ≤ T.card^2 := by rw [offDiag_card,pow_two];omega
  have mass : (∑ u : I → H, f u) ≤ ∑ _u : I → H, (Q*T.card^2 + 2*g*(crowd T).card) := by
    unfold f Q
    rw [sum_add_distrib,←mul_sum,←mul_sum,sum_const,card_univ,smul_eq_mul]
    linarith only [Nat.mul_le_mul_left (Fintype.card H)
      (first.trans (Nat.mul_le_mul_left _ cmp)),Nat.mul_le_mul_left (2*g) second]
  obtain ⟨u,_,win⟩ := exists_le_of_sum_le univ_nonempty mass
  exact ⟨u,win⟩

end
end Green40Record.Head

/- A shortage of disjoint representatives consumes either quadratic
load deviation or a proportionate number of intersecting pairs. -/
namespace Green40Record.Head
open Finset Green40Leaders
open scoped Classical
noncomputable section

variable {I H : Type} [Fintype I] [AddCommGroup H] [Fintype H]
  {A B : Finset I} {T : Finset (Finset I)} {X : Finset (Finset I × Finset I)}
  {j q R g : ℕ} {u : I → H}

omit [Fintype I] in
theorem local_cost (Q q g : ℕ) (T : Finset (Finset I)) :
    g^2 * (if (thin T).card < q then 1 else 0) + 2*Q*(q*Q+g)*T.card ≤
    Q^2*T.card^2 + (q*Q+g)^2 + 2*Q*g*(crowd T).card := by
  split
  next few =>
    have cover : T.card ≤ q + (crowd T).card := (thin_loss T).trans (Nat.add_le_add_right few.le _)
    linarith only [two_mul_le_add_sq (Q*T.card) (q*Q),Nat.mul_le_mul_left (2*Q*g) cover]
  next =>
    linarith only [two_mul_le_add_sq (Q*T.card) (q*Q+g),Nat.zero_le (2*Q*g*(crowd T).card)]

def misses (u : I → H) (T : Finset (Finset I)) (q : ℕ) :=
  univ.filter fun y => (thin (row u T y)).card < q

omit [Fintype I] in
theorem cost (u : I → H) (T : Finset (Finset I)) (eq : q*Fintype.card H+g = T.card) :
    g^2*(misses u T q).card + Fintype.card H*T.card^2 ≤
      (Fintype.card H)^2*(ties T.offDiag u).card + (Fintype.card H)^2*T.card +
      2*Fintype.card H*g*(ties (crowd T) u).card := by
  have mass := sum_le_sum (s:=univ) (fun y _ => local_cost (Fintype.card H) q g (row u T y))
  simp only [eq,sum_add_distrib,←mul_sum,row_sum,square_sum,crowd_sum,
    sum_const,card_univ,smul_eq_mul] at mass
  rw [misses,card_filter]
  linarith only [mass]

theorem balanced (H : Type) [AddCommGroup H] [Fintype H] (T : Finset (Finset I))
    (eq : q*Fintype.card H+g = T.card) :
    ∃ (u : I → H) (B : Finset H) (P : H → Finset (Finset I)),
      g^2*B.card ≤ (Fintype.card H)^2*T.card + 2*g*(crowd T).card ∧
      ∀ y ∉ B, (P y).card = q ∧ P y ⊆ row u T y ∧ (P y : Set (Finset I)).PairwiseDisjoint id := by
  obtain ⟨u,avg⟩ := average H T g
  let B := misses u T q
  let P := fun y => thin (row u T y)
  have choose (y : H) : ∃ A ⊆ P y, y ∉ B → A.card = q := by
    by_cases hy : y ∈ B
    · exact ⟨∅,empty_subset _,fun h => (h hy).elim⟩
    have le : q ≤ (P y).card := not_lt.mp (fun h => hy (mem_filter.mpr ⟨mem_univ _,h⟩))
    obtain ⟨A,sub,sz⟩ := exists_subset_card_eq le
    exact ⟨A,sub,fun _ => sz⟩
  choose A sub sz using choose
  refine ⟨u,B,A,?_,?_⟩
  · unfold B
    linarith only [cost u T eq,avg]
  · intro y hy
    exact ⟨sz y hy,fun _ h => (mem_sdiff.mp (sub y h)).1,
      fun _ ha _ hb ne => thin_disjoint _ (sub y ha) (sub y hb) ne⟩

end
end Green40Record.Head

end Astra
