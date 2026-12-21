module

public import Astra.Fresh
public import Astra.Potential

/-!
# Disjoint representations with untagged columns

At a fresh position a label can complete a representation using d
previous positions. Losses come from repeated d-sums and from positions
already used by this row. We retain a maximum matching of size at most q.
-/
@[expose] public section

namespace Astra.Hamming.Sequential
open Finset Green40Leaders Green40Record Real
open scoped Classical
noncomputable section

variable {m d q r e u P a : ℕ} {Y : Type} [AddCommGroup Y] {c : Fin m → Y}
  {S : Finset (Fin m)} {i : Fin m} {y : Y} {F : Finset (Finset (Fin m))}

def collisions (d : ℕ) (c : Fin m → Y) (S : Finset (Fin m)) :=
  (Head.ties (S.powersetCard d).offDiag c).card

theorem updateSum {A : Finset (Fin m)} (h : i ∉ A) (v : Y) :
    total (Function.update c i v) A = total c A := by
  apply sum_congr rfl
  intro j hj
  exact Function.update_of_ne (show j ≠ i by rintro rfl;contradiction) _ _

theorem collisions_mono (hi : i ∉ S) (v : Y) :
    collisions d c S ≤ collisions d (Function.update c i v) (insert i S) := by
  apply card_le_card
  rintro ⟨A,B⟩ h
  obtain ⟨h,eq⟩ := mem_filter.mp h
  obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp h
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp ha
  obtain ⟨sb,cb⟩ := mem_powersetCard.mp hb
  refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_powersetCard.mpr
    ⟨sa.trans (subset_insert _ _),ca⟩,mem_powersetCard.mpr
    ⟨sb.trans (subset_insert _ _),cb⟩,ne⟩,?_⟩
  change total (Function.update c i v) A = total _ B
  rw [updateSum (fun h => hi (sa h)),updateSum (fun h => hi (sb h))]
  exact eq

structure Pack (r q : ℕ) (c : Fin m → Y) (S : Finset (Fin m)) (y : Y)
    (F : Finset (Finset (Fin m))) : Prop where
  bound : F.card ≤ q
  valid : ∀ A ∈ F, A.card = r ∧ total c A = y ∧ A ⊆ S
  sep : (F : Set (Finset (Fin m))).PairwiseDisjoint id

def best (r q : ℕ) (c : Fin m → Y) (S : Finset (Fin m)) (y : Y) :=
  (univ.filter (Pack r q c S y)).sup card

theorem Pack.le (h : Pack r q c S y F) : F.card ≤ best r q c S y :=
  le_sup (f:=card) (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem attain (r q : ℕ) (c : Fin m → Y) (S : Finset (Fin m)) (y : Y) :
    ∃ F, Pack r q c S y F ∧ F.card = best r q c S y := by
  have empty : Pack r q c S y ∅ := ⟨by simp,by simp,by simp⟩
  obtain ⟨F,hF,eq⟩ := exists_mem_eq_sup _
    (show (univ.filter (Pack r q c S y)).Nonempty from
      ⟨∅,mem_filter.mpr ⟨mem_univ _,empty⟩⟩) card
  exact ⟨F,(mem_filter.mp hF).2,eq.symm⟩

theorem Pack.retain (h : Pack r q c S y F) (hi : i ∉ S) (v : Y) :
    Pack r q (Function.update c i v) (insert i S) y F := by
  refine ⟨h.bound,?_,h.sep⟩
  intro A ha
  obtain ⟨sz,eq,sub⟩ := h.valid A ha
  exact ⟨sz,(updateSum (fun z => hi (sub z)) v).trans eq,sub.trans (subset_insert _ _)⟩

def fresh (d : ℕ) (c : Fin m → Y) (S : Finset (Fin m)) (y : Y)
    (F : Finset (Finset (Fin m))) :=
  ((S.powersetCard d).filter fun A => Disjoint A (F.biUnion id)).image (fun A => y-total c A)

theorem Pack.grow (h : Pack (d+1) q c S y F) (hi : i ∉ S)
    (small : F.card < q) {v : Y} (ok : v ∈ fresh d c S y F) :
    F.card+1 ≤ best (d+1) q (Function.update c i v) (insert i S) y := by
  obtain ⟨A,ha,rfl⟩ := mem_image.mp ok
  obtain ⟨ha,free⟩ := mem_filter.mp ha
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp ha
  have new : insert i A ∉ F := fun hA => hi ((h.valid _ hA).2.2 (mem_insert_self _ _))
  have miss : i ∉ A := fun hA => hi (sub hA)
  rw [←card_insert_of_notMem new]
  apply Pack.le
  have old := h.retain hi (y-total c A)
  refine ⟨by rw [card_insert_of_notMem new];exact small,?_,?_⟩
  · intro B hb
    rcases mem_insert.mp hb with rfl|b
    · refine ⟨by rw [card_insert_of_notMem miss,sz],?_,insert_subset_insert _ sub⟩
      rw [total,sum_insert miss,Function.update_self]
      change y-total c A + total (Function.update c i _) A = y
      rw [updateSum miss,sub_add_cancel]
    · exact old.valid B b
  rw [coe_insert]
  apply h.sep.insert
  intro B hb _
  apply disjoint_left.mpr
  intro j hj hB
  rcases mem_insert.mp hj with rfl|t
  · exact hi ((h.valid _ hb).2.2 hB)
  · exact disjoint_left.mp free t (mem_biUnion.mpr ⟨B,hb,hB⟩)

theorem Pack.many (h : Pack (d+1) q c S y F) (small : collisions d c S ≤ e) :
    S.card.choose d ≤ (fresh d c S y F).card + (e + q*(d+1)*(m-1).choose (d-1)) := by
  let T := S.powersetCard d
  let D := Head.ties T.offDiag c
  let R := T \ D.image Prod.fst
  have sz : ∀ A ∈ R, A.card=d := fun _ hA => (mem_powersetCard.mp (mem_sdiff.mp hA).1).2
  have loss : S.card.choose d ≤ R.card + e := by
    rw [←card_powersetCard]
    exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (card_image_le.trans small) _)
  have size : (F.biUnion id).card ≤ q*(d+1) :=
    (card_biUnion_le_card_mul F id (d+1) (fun A ha => (h.valid A ha).1.le)).trans
      (Nat.mul_le_mul_right _ h.bound)
  let U := R.filter fun A => Disjoint A (F.biUnion id)
  have useful : U.card ≤ (fresh d c S y F).card := by
    have inj : Set.InjOn (fun A => y-total c A) U := by
      intro A ha B hb eq
      have ha' := mem_sdiff.mp (mem_filter.mp ha).1
      have hb' := mem_sdiff.mp (mem_filter.mp hb).1
      by_contra ne
      exact ha'.2 (mem_image.mpr ⟨(A,B),mem_filter.mpr
        ⟨mem_offDiag.mpr ⟨ha'.1,hb'.1,ne⟩,sub_right_inj.mp eq⟩,rfl⟩)
    rw [←card_image_of_injOn inj]
    apply card_le_card
    apply image_mono
    intro A ha
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩
  have old : R.card ≤ U.card + q*(d+1)*(m-1).choose (d-1) :=
    (avoidLoss sz _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ size) _)
  omega

end
end Astra.Hamming.Sequential
