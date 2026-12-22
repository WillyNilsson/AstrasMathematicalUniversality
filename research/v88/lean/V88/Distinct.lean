import V88.Charges

/-! To test a family of upper bounds it suffices to use one point
at each of finitely many distinct primes and a separate trivial test. -/

open NumberField IsDedekindDomain Real Tensor Finset
open scoped NNReal Classical

noncomputable section

namespace V88.Places

variable {K : Type} [Field K] [NumberField K]

/-- At each prime the rate is in units of log loss per order. -/
def Distinct (H h : ℝ) (OK : ValuedPoint (𝓞 K) → ℝ → Prop) : Prop :=
  (∀ v u, Trivial v → OK v u → H ≤ u) ∧
  ∀ (S : Finset (Prime K)) (v : S → ValuedPoint (𝓞 K)) (t u : S → ℝ),
    (∀ p, 0 < t p) → (∀ p, AtRate (v p) p (t p)) → (∀ p, OK (v p) (u p)) →
    ∑ p : S, p.val.normalizedLogNorm * ((H - u p) / t p) ≤ h

variable (W : WeightedValuedPoints K) {H h : ℝ} {OK : ValuedPoint (𝓞 K) → ℝ → Prop}
    (test : Distinct H h OK) (u : W.ι → ℝ)
    (hu : ∀ i, 0 < W.weight i → OK (base W i) (u i))

private theorem regroup (I : Finset W.ι) (active : ∀ i ∈ I, 0 < W.weight i ∧ u i < H)
    (p : W.ι → Prime K) (t : W.ι → ℝ)
    (ht : ∀ i ∈ I, 0 < t i)
    (atp : ∀ i ∈ I, AtRate (base W i) (p i) (t i))
    (ok : ∀ i ∈ I, OK (base W i) (u i)) (bound : Distinct H h OK) :
    ∑ i ∈ I, W.weight i * (H-u i) ≤ W.massCoeff * h := by
  let S := I.image p
  let J := fun q : S => I.filter (fun i => p i = q.val)
  let r := fun i => (H-u i) / t i
  have source (q : S) : (J q).Nonempty := by
    obtain ⟨i,hi,eq⟩ := mem_image.mp q.property
    exact ⟨i,mem_filter.mpr ⟨hi,eq⟩⟩
  choose b mem best using fun q : S => exists_max_image (J q) r (source q)
  have old (q : S) : b q ∈ I := (mem_filter.mp (mem q)).1
  have part (q : S) : ∑ i ∈ J q, W.weight i * (H-u i) ≤
      W.massCoeff * (q.val.normalizedLogNorm * r (b q)) := by
    have rpos : 0 ≤ r (b q) := div_nonneg
      (sub_nonneg.mpr (active _ (old q)).2.le) (ht _ (old q)).le
    have lim := cap W q (J q) t (fun i hi => (ht _ (mem_filter.mp hi).1).le) (by
      intro i hi
      obtain ⟨hold,eq⟩ := mem_filter.mp hi
      rw [← eq]
      exact atp i hold)
    rw [← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right lim rpos)
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hit := ht i (mem_filter.mp hi).1
    calc W.weight i * (H-u i) = W.weight i * t i * r i := by
           dsimp [r]
           field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (best q i hi) (mul_nonneg (weight W i) hit.le)
  have total := bound.2 S (fun q => base W (b q)) (fun q => t (b q)) (fun q => u (b q))
    (fun q => ht _ (old q)) (fun q => by
      rw [← (mem_filter.mp (mem q)).2]
      exact atp _ (old q)) (fun q => ok _ (old q))
  have maps (i) (hi : i ∈ I) : p i ∈ S := mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to maps, ← sum_coe_sort S]
  refine (sum_le_sum (fun q _ => part q)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left total (mass W)

include test hu in
theorem aggregate : H ≤ ∑ i, W.weight i * u i + W.massCoeff * h := by
  let I := univ.filter (fun i => 0 < W.weight i ∧ u i < H)
  have active (i) (hi : i ∈ I) := (mem_filter.mp hi).2
  have collapse : ∑ i ∈ I, W.weight i * (H-u i) ≤ W.massCoeff * h := by
    have data (i) (hi : i ∈ I) : ∃ (p : Prime K) (t : ℝ), 0 < t ∧ AtRate (base W i) p t := by
      have hw := (active _ hi).1
      exact (classify _ (faithful W i hw)).resolve_left fun tr =>
        (active _ hi).2.not_ge (test.1 _ _ tr (hu _ hw))
    rcases I.eq_empty_or_nonempty with emp | ex
    · have hpos : 0 ≤ h := by
        simpa using test.2 ∅ (fun q => (notMem_empty _ q.property).elim) (fun _ => 0) (fun _ => 0)
          (fun q => (notMem_empty _ q.property).elim) (fun q => (notMem_empty _ q.property).elim) (fun q => (notMem_empty _ q.property).elim)
      rw [emp,sum_empty]
      exact mul_nonneg (mass W) hpos
    obtain ⟨i,hi⟩ := ex
    have pn : Nonempty (Prime K) := ⟨(data i hi).choose⟩
    choose! p t pos spec using data
    exact regroup W u I active p t pos spec (fun i hi => hu _ (active i hi).1) test
  have top : ∑ i, W.weight i * (H-u i) ≤ ∑ i ∈ I, W.weight i * (H-u i) := by
    unfold I
    rw [sum_filter]
    refine sum_le_sum fun i _ => ?_
    split
    · exact le_rfl
    · next no =>
      by_cases hw : 0 < W.weight i
      · exact mul_nonpos_of_nonneg_of_nonpos hw.le (sub_nonpos.mpr
          (le_of_not_gt fun h => no ⟨hw,h⟩))
      · rw [(weight W i).antisymm (not_lt.mp hw) |>.symm, zero_mul]
  have res := top.trans collapse
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, W.sum_weight, one_mul] at res
  linarith

end V88.Places
