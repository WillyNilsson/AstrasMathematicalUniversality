module

public import Astra.RowTotal

/-!
# Choosing one head assignment

Pay for ordered collisions in the same average as the row weights.
This ensures that the selected assignment has not exceeded the
collision budget, so every deficient row still carries weight.
-/
@[expose] public section

namespace Astra.Hamming.Sequential
open Finset Green40Leaders Green40Record Real
open scoped Classical
noncomputable section

variable {m d q r e u P a : ℕ} {Y : Type} [AddCommGroup Y] {c : Fin m → Y}
  {S : Finset (Fin m)} {i : Fin m} {y : Y} {F : Finset (Finset (Fin m))}

variable [Fintype Y]

theorem pickAssignment {U : Type} [Fintype U] [Nonempty U] {M : ℕ}
    (mp : 0 < M) (pp : 0 < P) (ap : 0 < a)
    (cost : U → ℕ) (weight : U → ℝ) (nn : ∀ c, 0 ≤ weight c)
    (first : P * (∑ c, cost c) ≤ Fintype.card U * M)
    (second : 2*(a:ℝ)*(∑ c, weight c) ≤ P* (Fintype.card U:ℝ)) :
    ∃ c, cost c ≤ 2*M/P ∧ (a:ℝ)*weight c ≤ P := by
  have pm : (0:ℝ)<M := by exact_mod_cast mp
  have p : (0:ℝ)<P := by exact_mod_cast pp
  let f := fun c => (P:ℝ)*(P* (cost c:ℝ)) + (2*M)*(a*weight c)
  have f1 : (P:ℝ) * (∑ c, (cost c:ℝ)) ≤ Fintype.card U * (M:ℝ) := by
    exact_mod_cast first
  have cmp : ∑ c, f c ≤ ∑ _ : U, (2:ℝ)*M*P := by
    simp only [f,sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left f1 p.le,mul_le_mul_of_nonneg_left second pm.le]
  obtain ⟨c,_,h⟩ := exists_le_of_sum_le univ_nonempty cmp
  unfold f at h
  have nw : 0 ≤ (2:ℝ)*M*(a*weight c) := by have := nn c;positivity
  have nc : 0 ≤ (P:ℝ)*(P* (cost c:ℝ)) := by positivity
  refine ⟨c,(Nat.le_div_iff_mul_le pp).mpr ?_,?_⟩
  · have x : (cost c:ℝ)*P ≤ 2*(M:ℝ) := by
      apply le_of_mul_le_mul_left _ p
      linarith only [h,nw]
    exact_mod_cast x
  · apply le_of_mul_le_mul_left _ pm
    linarith only [h,nc]

def budget (d m P : ℕ) := 2*(m.choose d)^2/P

theorem collisionsTotal (d m : ℕ) :
    Fintype.card Y * (∑ c : Fin m → Y, collisions d c univ) ≤
      Fintype.card (Fin m → Y) * (m.choose d)^2 := by
  let T := (univ : Finset (Fin m)).powersetCard d
  have h := Head.mean_ties (X:=T.offDiag) Y (fun p hp => (mem_offDiag.mp hp).2.2)
  rw [Subsingleton.elim (fun a b : Fin m => Classical.propDecidable (a=b))
    (inferInstance : DecidableEq (Fin m))] at h
  apply h.trans
  apply Nat.mul_le_mul_left
  have h : T.offDiag ⊆ T ×ˢ T := by
    intro x hx
    obtain ⟨a,b,_⟩ := mem_offDiag.mp hx
    exact mem_product.mpr ⟨a,b⟩
  simpa only [card_product,T,card_powersetCard,card_univ,Fintype.card_fin,sq]
    using card_le_card h

theorem assign (Y : Type) [AddCommGroup Y] [Fintype Y] (dm : d ≤ m) (ap : 0 < a)
    {z t : ℝ} (hz : 0 ≤ z)
    (low : z*q + t ≤ decay z (exposure d m q (budget d m (Fintype.card Y)) m (Fintype.card Y)))
    (high : 2*(a:ℝ) ≤ exp t) :
    ∃ (c : Fin m → Y) (B : Finset Y) (L : Y → Finset (Finset (Fin m))),
      a*B.card ≤ Fintype.card Y ∧
      ∀ y ∉ B, (L y).card=q ∧ (∀ A ∈ L y, A.card=d+1 ∧ total c A=y ∧
        A ∈ (univ : Finset (Fin m)).powersetCard (d+1)) ∧
        (L y : Set (Finset (Fin m))).PairwiseDisjoint id := by
  let P := Fintype.card Y
  let e := budget d m P
  let W := fun c : Fin m → Y => ∑ y, row z d q e c univ y
  have nn (c) : 0 ≤ W c := by
    apply sum_nonneg
    intro y _
    unfold row
    split
    · exact charge_nn _ _ _
    · exact le_rfl
  have second : 2*(a:ℝ)*(∑ c, W c) ≤ P* (Fintype.card (Fin m → Y):ℝ) := by
    apply (mul_le_mul_of_nonneg_left (totalAverage hz _ _ _ _ low) (by positivity : 0 ≤ 2*(a:ℝ))).trans
    rw [←mul_assoc,←mul_assoc,exp_neg]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((mul_inv_le_iff₀ (exp_pos _)).mpr (by rw [one_mul];exact high)) (Nat.cast_nonneg P))
      (Nat.cast_nonneg (Fintype.card (Fin m → Y)))).trans
    rw [one_mul]
  have mp : 0 < m.choose d := Nat.choose_pos dm
  obtain ⟨c,hc,small⟩ := pickAssignment (by positivity : 0 < (m.choose d)^2)
    Fintype.card_pos ap (fun c : Fin m → Y => collisions d c univ) W nn
    (collisionsTotal d m) second
  choose L valid eq using fun y => attain (d+1) q c univ y
  let B := univ.filter (fun y => (L y).card < q)
  have count : (B.card:ℝ) ≤ W c := by
    unfold B W
    rw [card_filter]
    push_cast
    apply sum_le_sum
    intro y _
    rw [row,ite_eq_left (show collisions d c univ ≤ e from hc),←eq y]
    split
    · next h => simpa using charge_lower hz h
    · simpa using charge_nn z q (L y).card
  refine ⟨c,B,L,?_,?_⟩
  · exact_mod_cast (mul_le_mul_of_nonneg_left count (Nat.cast_nonneg a)).trans small
  intro y hy
  have h := valid y
  refine ⟨le_antisymm h.bound (not_lt.mp fun n => hy (mem_filter.mpr ⟨mem_univ _,n⟩)),?_,h.sep⟩
  intro A ha
  obtain ⟨sz,s,sub⟩ := h.valid A ha
  exact ⟨sz,s,mem_powersetCard.mpr ⟨sub,sz⟩⟩

end
end Astra.Hamming.Sequential
