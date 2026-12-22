import V88.Orders

/-! Exact log-sum formula for a tagged sum, with both zero and positive width. -/

open OAI.NumberTheory.ExtendedRiemannHypothesis
open Tensor TensorClass Partitions Real Finset Discrete MulAction
open Fintype (card)
open scoped Classical

noncomputable section

namespace V88.Direct

variable {V X S I A : Type} [ValuedSeminormedRing A] [Fintype X] [Fintype I]
    [Fintype V] [Nonempty V] (F : Functional A S) (y : V → S)
    (κ : Partitions V X) (T : I → X → A)

omit [Nonempty V] in
theorem tag_nonneg : 0 ≤ tagSize F y κ T := (F.comap y).nonneg _

omit [Nonempty V] in
theorem chunk_nonneg {n : ℕ} (a : Set (Fin n → I)) : 0 ≤ chunk F y κ T a :=
  (F.comap y).nonneg _

theorem chunk_root (h : 0 < F.ghzRate y) {n : ℕ} (w : Fin n → I) :
    chunk F y κ T (rearrangements w) ^ (F.ghzRate y)⁻¹ =
      card (rearrangements w) * ∏ i, (F.comap y (classOf κ (T (w i)))) ^ (F.ghzRate y)⁻¹ := by
  rw [chunk_eq, mul_comm (F.ghzRate y), exp_mul, exp_log (by positivity)]
  simp [mul_rpow, prod_nonneg, finsetProd_rpow, rpow_nonneg, h.ne']

theorem tag_root (h : 0 < F.ghzRate y) :
    tagSize F y κ T ^ (F.ghzRate y)⁻¹ =
      ∑ i, (F.comap y (classOf κ (T i))) ^ (F.ghzRate y)⁻¹ := by
  let a (i) := (F.comap y (classOf κ (T i))) ^ (F.ghzRate y)⁻¹
  have ha (i) : 0 ≤ a i := Real.rpow_nonneg ((F.comap y).nonneg _) _
  have hs : 0 ≤ ∑ i, a i := sum_nonneg fun i _ => ha i
  apply le_antisymm
  · rw [rpow_inv_le_iff_of_pos (tag_nonneg ..) hs h]
    apply upper F y κ T _ (rpow_nonneg hs _)
    intro n w
    rw [rpow_pow_comm hs, ← rpow_inv_le_iff_of_pos (chunk_nonneg ..)
      (pow_nonneg hs n) h, chunk_root F y κ T h]
    exact rearrangements.card_mul_prod_le w ha
  apply sum_le_of_card_mul_prod_le (rpow_nonneg (tag_nonneg ..) _)
  intro n w
  rw [← chunk_root F y κ T h, rpow_pow_comm (tag_nonneg ..)]
  exact rpow_le_rpow (chunk_nonneg ..) (below F y κ T w) (by positivity)

theorem one_term (i : I) : F.comap y (classOf κ (T i)) ≤ tagSize F y κ T := by
  let v : V := Classical.arbitrary V
  apply (F.comap y).isAsympMonotone.monotone
  apply IsSimulatedBy.classOf_le
  refine IsSimulatedBy.of_injective (h := fun s => (s,i))
    (fun _ _ h => congrArg Prod.fst h) (fun _ _ => rfl) ?_
    (fun _ _ _ _ _ h => h.1)
  rintro ⟨x,j⟩ _ near
  obtain ⟨z,⟨t,_,rfl⟩,same⟩ := near v
  exact ⟨x, Prod.ext rfl (Eq.symm same.2)⟩

private theorem scale_root {x w : ℝ} (hx : 0 ≤ x) (hw : 0 < w) :
    expBot (scaleBot w (logBot x)) = x ^ w := by
  rcases hx.eq_or_lt with h|h
  · rw [← h, logBot_zero, scaleBot_bot, expBot_bot, zero_rpow hw.ne']
  rw [logBot_of_ne_zero h.ne', scaleBot_coe, expBot_coe, rpow_def_of_pos h, mul_comm]

theorem tag_soft :
    logBot (tagSize F y κ T) = soft (F.ghzRate y)
      (fun i => logBot (F.comap y (classOf κ (T i)))) := by
  rcases (F.ghzRate_nonneg y).eq_or_lt with h|h
  · rw [← h, soft_zero]
    apply le_antisymm
    · let b := univ.sup (fun i => logBot (F.comap y (classOf κ (T i))))
      have le (i : I) (_ : i ∈ univ) :
          F.comap y (classOf κ (T i)) ≤ expBot b := by
        rw [← expBot_logBot ((F.comap y).nonneg (classOf κ (T i)))]
        exact expBot_le_expBot.mpr (le_sup (f := fun i =>
          logBot (F.comap y (classOf κ (T i)))) (mem_univ i))
      change logBot _ ≤ b
      rw [← expBot_le_expBot, expBot_logBot (tag_nonneg ..)]
      let μ (i : I) (s : X × I) := if s.2 = i then T i s.1 else 0
      have u (i : I) (_ : i ∈ univ) : F.comap y (classOf (κ.prod ⊥) (μ i)) ≤ expBot b := by
        refine le_trans ((F.comap y).isAsympMonotone.monotone
          (IsSimulatedBy.classOf_le ?_)) (le i (mem_univ i))
        exact (IsSimulatedBy.and_of_injective (f := fun x => (x,i))
          (fun _ _ h => congrArg Prod.fst h) (by simp [μ])
          (by simp [μ]) (by simp)).2
      have eq : tagged T = ∑ i, μ i := by ext; simp [tagged,μ]
      have sum_bound := F.apply_sum_le y univ (expBot_nonneg b) u
      rw [← h, zero_mul, exp_zero, mul_one, ← eq] at sum_bound
      exact sum_bound
    exact Finset.sup_le (fun i _ => logBot_mono ((F.comap y).nonneg _) (one_term F y κ T i))
  apply (scaleBot_injective (inv_pos.mpr h).ne')
  apply expBot_injective
  rw [scale_root (tag_nonneg ..) (inv_pos.mpr h), expBot_soft h.ne', tag_root F y κ T h]
  exact sum_congr rfl fun _ _ => (scale_root ((F.comap y).nonneg _) (inv_pos.mpr h)).symm

end V88.Direct
