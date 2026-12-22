import V88.Exposure

/-! Compactness promotes tests with a varying competitor to one in a prescribed
geometry with a required single score. The availability of the scalar tests
from prime products is an input to this part of the proof. -/

noncomputable section

open Set

namespace V88.Exposure

variable {X I : Type*} [TopologicalSpace X] {K : Set X}
  (w t : I → ℝ) (H : I → X → ℝ)

def penalty (s : Finset I) (x : X) : ℝ := ∑ i ∈ s, gap (w i) (t i) (H i x)

omit [TopologicalSpace X] in
theorem penalty_nonneg (hw : ∀ i, 0 < w i) (s : Finset I) (x : X) :
    0 ≤ penalty w t H s x :=
  Finset.sum_nonneg fun i _ => gap_nonneg (hw i) _ _

omit [TopologicalSpace X] in
theorem penalty_zero (hw : ∀ i, 0 < w i) (s : Finset I) (x : X) :
    penalty w t H s x = 0 ↔ ∀ i ∈ s, H i x = t i := by
  unfold penalty
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => gap_nonneg (hw i) _ _)]
  exact forall_congr' fun i => forall_congr' fun _ => gap_eq_zero (hw i)

theorem penalty_continuous (hc : ∀ i, Continuous (H i)) (s : Finset I) :
    Continuous (penalty w t H s) :=
  continuous_finsetSum s fun i _ => (gap_continuous _ _).comp (hc i)

/-- The compact fiber argument at a fixed threshold. Only upper semicontinuity
of the objective, continuity of geometric coordinates and the stated boundedness
are used. No simultaneous optimization hypothesis is required. -/
theorem fiber_iff (hw : ∀ i, 0 < w i) (hc : ∀ i, Continuous (H i)) (hK : IsCompact K)
    {A : X → ℝ} (ha : UpperSemicontinuous A) {B : ℝ} (hb : ∀ x ∈ K, A x ≤ B)
    (u : ℝ) :
    (∃ x ∈ K, u ≤ A x ∧ ∀ i, H i x = t i) ↔
    ∀ s : Finset I, ∀ k : ℝ, 0 < k → ∃ x ∈ K, u ≤ A x - k * penalty w t H s x := by
  constructor
  · rintro ⟨x, hx, hu, he⟩ s k _
    refine ⟨x, hx, ?_⟩
    rwa [(penalty_zero w t H hw s x).mpr (fun i _ => he i), mul_zero, sub_zero]
  intro ht
  let L : Set X := K ∩ A ⁻¹' Ici u
  have hL : IsCompact L := hK.inter_right (ha.isClosed_preimage u)
  have get (s : Finset I) (k : ℝ) (hk : 0 < k) :
      ∃ x ∈ L, k * penalty w t H s x ≤ B - u := by
    obtain ⟨x, hx, hu⟩ := ht s k hk
    have hn := mul_nonneg hk.le (penalty_nonneg w t H hw s x)
    exact ⟨x, ⟨hx, show u ≤ A x by linarith⟩, by linarith [hb x hx]⟩
  let Z : I → Set X := fun i => {x | H i x = t i}
  have closed (i : I) : IsClosed (Z i) := isClosed_eq (hc i) continuous_const
  have fin (s : Finset I) : (L ∩ ⋂ i ∈ s, Z i).Nonempty := by
    obtain ⟨x, hx, -⟩ := get s 1 one_pos
    obtain ⟨y, hy, hmin⟩ := hL.exists_isMinOn ⟨x,hx⟩
      (penalty_continuous w t H hc s).continuousOn
    have hz : penalty w t H s y = 0 := by
      by_contra hn
      have hp := lt_of_le_of_ne (penalty_nonneg w t H hw s y) (Ne.symm hn)
      let k := max 1 ((B-u) / penalty w t H s y + 1)
      have hk : 0 < k := lt_of_lt_of_le one_pos (le_max_left ..)
      have hk' : (B-u) / penalty w t H s y < k :=
        lt_of_lt_of_le (lt_add_one _) (le_max_right ..)
      obtain ⟨z, hz, hz'⟩ := get s k hk
      have he := mul_le_mul_of_nonneg_left (hmin hz) hk.le
      exact (not_le_of_gt ((div_lt_iff₀ hp).mp hk')) (he.trans hz')
    exact ⟨y, hy, mem_iInter₂.mpr ((penalty_zero w t H hw s y).mp hz)⟩
  obtain ⟨x, hx, hx'⟩ := hL.inter_iInter_nonempty Z closed fin
  exact ⟨x, hx.1, hx.2, mem_iInter.mp hx'⟩

end V88.Exposure
