module

public import Astra.Spread

/-!
# One target and r columns

The extra summand is indexed separately. Even repeated values therefore
produce r distinct bit positions in the final cover.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Green40Record.RFSpread
open scoped Classical
noncomputable section

/-- Outside E each element is a target plus r columns at distinct indices. -/
def Generates {I G : Type} [AddCommGroup G] (r : ℕ) (c : I → G) (T E : Finset G) : Prop :=
  ∀ g ∉ E, ∃ t ∈ T, ∃ A : Finset I, A.card = r ∧ t + ∑ i ∈ A, c i = g

variable {m s r : ℕ}

def joinEdge (p : Fin s × Finset (Fin m)) : Finset (Fin m ⊕ Fin s) :=
  insert (.inr p.1) (p.2.map Function.Embedding.inl)

theorem edgeInj : Function.Injective (joinEdge (m:=m) (s:=s)) := by
  rintro ⟨i,A⟩ ⟨j,B⟩ he
  have hh : Sum.inr i ∈ joinEdge (m:=m) (j,B) := he ▸ mem_insert_self _ _
  have eq : i = j := by simpa [joinEdge,mem_map] using hh
  apply Prod.ext eq
  change A = B
  ext a
  simpa [joinEdge,mem_map] using
    (show Sum.inl a ∈ joinEdge (i,A) ↔ Sum.inl a ∈ joinEdge (j,B) by rw [he])

def edges (m s r : ℕ) : Finset (Finset (Fin m ⊕ Fin s)) :=
  ((univ : Finset (Fin s)) ×ˢ (univ : Finset (Fin m)).powersetCard r).image joinEdge

theorem edgeCard : (edges m s r).card = s * m.choose r := by
  rw [edges,card_image_of_injective _ edgeInj,card_product,card_powersetCard,
    card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]

theorem edgeShape {A} (ha : A ∈ edges m s r) :
    ∃ (i : Fin s) (B : Finset (Fin m)), B.card = r ∧
      A = insert (.inr i) (B.map Function.Embedding.inl) := by
  obtain ⟨⟨i,B⟩,h,rfl⟩ := mem_image.mp ha
  exact ⟨i,B,(mem_powersetCard.mp (mem_product.mp h).2).2,rfl⟩

theorem edgeSize (A) (ha : A ∈ edges m s r) : A.card = r+1 := by
  obtain ⟨i,B,h,rfl⟩ := edgeShape ha
  rw [card_insert_of_notMem (by simp [mem_map]),card_map,h]

theorem splitTargets {W G : Type} [Fintype W] [AddCommGroup G] [Fintype G] [DecidableEq G]
    (w : (Fin m ⊕ Fin s) × W → G) (r : ℕ) :
    ∃ (c : Fin m × W → G) (T : Finset G),
      T.card ≤ s * Fintype.card W ∧ Generates r c T (expanded (edges m s r) w)ᶜ := by
  let c := fun p : Fin m × W => w (.inl p.1,p.2)
  let t := fun p : Fin s × W => w (.inr p.1,p.2)
  refine ⟨c,univ.image t,card_image_le.trans_eq (by simp),?_⟩
  intro g hg
  have good : g ∈ expanded (edges m s r) w := not_not.mp (mt mem_compl.mpr hg)
  obtain ⟨A,ha,v,hv⟩ := mem_expanded.mp good
  obtain ⟨i,B,hB,rfl⟩ := edgeShape ha
  let f : Fin m ↪ Fin m × W :=
    ⟨fun a => (a,v (.inl a)),fun _ _ h => congrArg Prod.fst h⟩
  refine ⟨t (i,v (.inr i)), mem_image_of_mem t (mem_univ _), B.map f, by rw [card_map,hB],?_⟩
  rw [sum_insert (by simp [mem_map]),sum_map] at hv
  rw [sum_map]
  exact hv

/-- The finite output of the two averaging arguments, with all sizes preserved. -/
theorem tagged {a L h u : ℕ} (K : Type) [Field K] [Fintype K]
    (Y : Type) [AddCommGroup Y] [Fintype Y]
    (up : 1 ≤ u) (mp : 0 < m)
    (large : r+1 ≤ Fintype.card K) (big : 3*a+1 ≤ Fintype.card K)
    (field : 2*a*u^2*L ≤ Fintype.card K)
    (long : 4*a*u*L^2*(r+1)^2*Fintype.card K ≤ m)
    (low : (u+1)*(Fintype.card K * Fintype.card Y) ≤ u*(s*m.choose r))
    (lim : (m+s).choose (r+1) ≤ L*(Fintype.card K*Fintype.card Y))
    (room : 2*Fintype.card Y ≤ h) :
    ∃ (c : Fin m × (Fin (2*Fintype.card Y+(h-2*Fintype.card Y)) → K) → Y × Ambient (h-2*Fintype.card Y) K Y (r+1))
      (T E : Finset (Y × Ambient (h-2*Fintype.card Y) K Y (r+1))),
      T.card ≤ s * Fintype.card K ^ h ∧
      a*E.card ≤ 2*Fintype.card (Y × Ambient (h-2*Fintype.card Y) K Y (r+1)) ∧
      Generates r c T E := by
  let l := h-2*Fintype.card Y
  have eq : 2*Fintype.card Y + l = h := Nat.add_sub_of_le room
  have sz : Fintype.card (Fin m ⊕ Fin s) = m+s := by simp
  obtain ⟨w,miss⟩ := spread K Y (edges m s r) (j:=r+1) (by omega) up
    (by omega) large big field (by omega) edgeSize (by rw [edgeCard]; exact low)
    (by rw [sz]; exact lim) l
  obtain ⟨c,T,price,gen⟩ := splitTargets w r
  rw [Fintype.card_fun,Fintype.card_fin,eq] at price
  exact ⟨c,T,_,price,miss,gen⟩

end
end Astra.Hamming
