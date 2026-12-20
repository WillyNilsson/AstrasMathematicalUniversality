module

public import Astra.Fresh
public import Astra.Potential

/-!
# Growing disjoint representations with chosen target labels

A state records a matching for every row and the target positions already
labelled. A new target can extend each eligible matching by one edge.
The same numerical value is used in all rows.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Green40Leaders Real
open scoped Classical
noncomputable section

variable {m s r q u : ℕ} {Y : Type} [AddCommGroup Y]

structure Matching (r q : ℕ) (c : Fin m → Y) (t : Fin s → Y) (J : Finset (Fin s))
    (y : Y) (P : Finset (Finset (Fin m ⊕ Fin s))) : Prop where
  size : P.card ≤ q
  valid : ∀ A ∈ P, A ∈ edges m s r
  sum : ∀ A ∈ P, total (Sum.elim c t) A = y
  old : ∀ A ∈ P, ∀ i, Sum.inr i ∈ A → i ∈ J
  sep : (P : Set (Finset (Fin m ⊕ Fin s))).PairwiseDisjoint id

variable {c : Fin m → Y} {t : Fin s → Y} {J : Finset (Fin s)}
  {y : Y} {P : Finset (Finset (Fin m ⊕ Fin s))} {j : Fin s}

theorem Matching.retain (h : Matching r q c t J y P) (hj : j ∉ J) (v : Y) :
    Matching r q c (Function.update t j v) (insert j J) y P := by
  refine ⟨h.size,h.valid,?_,fun A ha i hi => mem_insert_of_mem (h.old A ha i hi),h.sep⟩
  intro A ha
  refine Eq.trans ?_ (h.sum A ha)
  apply sum_congr rfl
  rintro (a|i) hi
  · rfl
  · have ne : i ≠ j := by rintro rfl;exact hj (h.old _ ha _ hi)
    simp [ne]

/-- Every label in the available list extends the matching if still needed. -/
theorem Matching.advance {F : Finset (Finset (Fin m))}
    (h : Matching r q c t J y P) (hj : j ∉ J)
    (sz : ∀ A ∈ F, A.card = r) (v : Y) (z : ℝ) :
    ∃ P' : Finset (Finset (Fin m ⊕ Fin s)),
      Matching r q c (Function.update t j v) (insert j J) y P' ∧
      charge z q P'.card ≤
        if v ∈ choices c F y P then exp (-z) * charge z q P.card else charge z q P.card := by
  have keep := h.retain hj v
  by_cases avail : v ∈ choices c F y P
  · rw [ite_eq_left avail]
    by_cases small : P.card < q
    · obtain ⟨A,ha,eq⟩ := mem_image.mp avail
      obtain ⟨ha,free⟩ := mem_filter.mp ha
      let B := joinEdge (j,A)
      have fresh : B ∉ P := fun hb => hj (h.old B hb j (mem_insert_self _ _))
      have count : (insert B P).card = P.card+1 := card_insert_of_notMem fresh
      refine ⟨insert B P,?_,by rw [count];exact charge_step _ _ _⟩
      have valid : B ∈ edges m s r := mem_image.mpr
        ⟨(j,A),mem_product.mpr ⟨mem_univ _,mem_powersetCard.mpr
          ⟨subset_univ A,sz A ha⟩⟩,rfl⟩
      refine ⟨by omega,?_,?_,?_,?_⟩
      · intro D hd
        exact (mem_insert.mp hd).elim (fun e => e.symm ▸ valid) (keep.valid D)
      · intro D hd
        rcases mem_insert.mp hd with rfl|d
        · unfold B joinEdge total
          rw [sum_insert (by simp [mem_map]),sum_map]
          change Function.update t j v j + total c A = y
          rw [Function.update_self,←eq,sub_add_cancel]
        · exact keep.sum D d
      · intro D hd i hi
        rcases mem_insert.mp hd with rfl|d
        · have e : i = j := by simpa [B,joinEdge,mem_map] using hi
          exact mem_insert.mpr (Or.inl e)
        · exact keep.old D d i hi
      · rw [coe_insert]
        apply keep.sep.insert
        intro D hd _
        apply disjoint_left.mpr
        intro i hi hi'
        change i ∈ B at hi
        change i ∈ D at hi'
        rcases mem_insert.mp hi with rfl|hcol
        · exact hj (h.old D hd _ hi')
        · obtain ⟨k,hk,rfl⟩ := mem_map.mp hcol
          exact disjoint_left.mp free hk (mem_filter.mpr
            ⟨mem_univ _,mem_biUnion.mpr ⟨D,hd,hi'⟩⟩)
    · exact ⟨P,keep,by simp [charge,small]⟩
  · exact ⟨P,keep,by rw [ite_eq_right avail]⟩

variable [Fintype Y]

/-- At each step choose a maximum-weight improvement, or any label
meeting the average. Previously matched edges remain valid. -/
theorem matchTargets {F : Finset (Finset (Fin m))} {e : ℕ}
    (sz : ∀ A ∈ F, A.card = r) (inj : Set.InjOn (total c) F)
    (loss : m.choose r ≤ F.card + e) (mean : Fintype.card Y * e ≤ (m.choose r)^2)
    (rp : 1 ≤ r) (mp : 0 < m) (up : 1 ≤ u)
    (room : m*m.choose r ≤ 4*(q*Fintype.card Y))
    (long : 4*u*(4+(r+1)*r)*q ≤ m)
    (S : Finset (Fin s)) :
    let z := priceRate u
    let p := avail u (m.choose r) (Fintype.card Y)
    ∃ (t : Fin s → Y) (F₀ : Y → Finset (Finset (Fin m ⊕ Fin s))),
      (∀ y, Matching r q c t S y (F₀ y)) ∧
      (∑ y, charge z q (F₀ y).card) ≤
        (Fintype.card Y : ℝ) * exp (z*q - S.card * decay z p) := by
  intro z p
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0,fun _ => ∅,fun _ => ?_,?_⟩
    · exact ⟨by simp,by simp,by simp,by simp,by simp⟩
    · simp only [card_empty,Nat.cast_zero,zero_mul,sub_zero,sum_const,card_univ,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      unfold charge
      split
      · simp
      · positivity
  | @insert j S hj ih =>
    obtain ⟨t,P,h,bound⟩ := ih
    let w := fun y => charge z q (P y).card
    let A := fun y => choices c F y (P y)
    have many (y : Y) : p * Fintype.card Y ≤ (A y).card :=
      avail_le up Fintype.card_pos (choicesBound sz inj loss mean rp mp room long y
        (h y).size (h y).valid)
    obtain ⟨v,hv⟩ := greedyLabel (by unfold z priceRate;positivity : 0 ≤ z)
      (avail_nn up _ _) w (fun _ => charge_nn _ _ _) A many
    choose P' valid improve using fun y => (h y).advance hj sz v z
    refine ⟨Function.update t j v,P',valid,?_⟩
    apply (sum_le_sum (s:=univ) (fun y _ => improve y)).trans
    apply hv.trans
    apply (mul_le_mul_of_nonneg_left bound (exp_pos _).le).trans_eq
    rw [mul_left_comm,←exp_add,card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
    congr 2
    ring

theorem targetedHeads (Y : Type) [AddCommGroup Y] [Fintype Y] (rp : 1 ≤ r)
    (mp : 0 < m) (up : 1 ≤ u)
    (room : m*m.choose r ≤ 4*(q*Fintype.card Y))
    (long : 4*u*(4+(r+1)*r)*q ≤ m)
    (low : (u+1)*(q*Fintype.card Y) ≤ u*(s*m.choose r)) :
    ∃ (w : Fin m ⊕ Fin s → Y) (B : Finset Y)
      (P : Y → Finset (Finset (Fin m ⊕ Fin s))),
      (B.card:ℝ) * exp (q/(20*(u:ℝ)^2)) ≤ Fintype.card Y ∧
      ∀ y ∉ B, (P y).card = q ∧
        (∀ A ∈ P y, A.card = r+1 ∧ total w A = y ∧ A ∈ edges m s r) ∧
        (P y : Set (Finset (Fin m ⊕ Fin s))).PairwiseDisjoint id := by
  obtain ⟨c,F,e,sz,inj,loss,mean⟩ := distinctSums Y m r
  obtain ⟨t,P,valid,bound⟩ := matchTargets sz inj loss mean rp mp up room long
    (univ : Finset (Fin s))
  let B := univ.filter fun y => (P y).card < q
  refine ⟨Sum.elim c t,B,P,?_,?_⟩
  · have cost : (B.card:ℝ) ≤ ∑ y, charge (priceRate u) q (P y).card := by
      calc
        _ = ∑ _y ∈ B, (1:ℝ) := by simp
        _ ≤ ∑ y ∈ B, charge (priceRate u) q (P y).card :=
          sum_le_sum (fun y h => charge_lower (by unfold priceRate;positivity) (mem_filter.mp h).2)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => charge_nn _ _ _)
    rw [card_univ,Fintype.card_fin] at bound
    have d := decay_bound up Fintype.card_pos low
    apply (mul_le_mul_of_nonneg_right (cost.trans bound) (exp_pos _).le).trans
    rw [mul_assoc,←exp_add]
    apply (mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (by linarith)) (Nat.cast_nonneg _)).trans_eq
    rw [mul_one]
  · intro y hy
    have h : ¬ (P y).card < q := fun h => hy (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact ⟨le_antisymm (valid y).size (le_of_not_gt h),
      fun A ha => ⟨edgeSize A ((valid y).valid A ha),(valid y).sum A ha,
        (valid y).valid A ha⟩,(valid y).sep⟩

end
end Astra.Hamming
