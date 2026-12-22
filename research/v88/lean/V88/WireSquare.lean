import V88.WireBend

/-! A simultaneous lower floor on two crossing short-wire losses at
every centre forces an explicit deficit at the original centre. -/
namespace V88.Shift
open Finset
noncomputable section

def node (r : ℝ) (m i j : ℕ) : Point := (center r m i,center r m j)

variable {d : Cost} {s : ℝ}

theorem Cap.square (h : Cap d s) {r R : ℝ} {m : ℕ} (hR : m*r < R) :
    (∑ j ∈ range m, ∑ i ∈ range m, loss d s r (node r m i j)) ≤
      m * (loss d s R (0,0) + 2*s*r^2*((m:ℝ)^2-1)/(3*(R-m*r))) := by
  have a := h.rows hR
  have b := h.flipCap.rows hR
  simp only [loss,node,sum_add_distrib]
  rw [sum_comm (f := fun i j => lossX (flip d) s r (center r m i) (center r m j))]
  exact le_trans (add_le_add a b) (le_of_eq (by ring))

theorem Cap.floorCost (h : Cap d s) {r R E : ℝ} {m : ℕ} (hm : 0 < m)
    (hR : m*r < R)
    (he : ∀ i ∈ range m, ∀ j ∈ range m, E ≤ loss d s r (node r m i j)) :
    m*E - 2*s*r^2*((m:ℝ)^2-1)/(3*(R-m*r)) ≤ loss d s R (0,0) := by
  have a := le_trans (sum_le_sum (s := range m) fun j hj =>
    sum_le_sum (s := range m) fun i hi => he i hi j hj) (h.square hR)
  simp only [sum_const,card_range,nsmul_eq_mul] at a
  exact sub_le_iff_le_add.mpr (le_of_mul_le_mul_left a (by positivity))

theorem Cap.oneCenter (h : Cap d s) {r R : ℝ} {m : ℕ} (hm : 0 < m)
    (hR : m*r < R) :
    ∃ i ∈ range m, ∃ j ∈ range m,
     m*loss d s r (node r m i j) ≤ loss d s R (0,0) +
      2*s*r^2*((m:ℝ)^2-1)/(3*(R-m*r)) := by
  have hn : (range m).Nonempty := ⟨0,mem_range.mpr hm⟩
  let v (k : ℕ × ℕ) := loss d s r (node r m k.1 k.2)
  obtain ⟨⟨i,j⟩,hij,b⟩ := exists_min_image (range m ×ˢ range m) v (hn.product hn)
  have e := h.floorCost (E := v (i,j)) hm hR
    fun i hi j hj => b (i,j) (mem_product.mpr ⟨hi,hj⟩)
  exact ⟨i,(mem_product.mp hij).1,j,(mem_product.mp hij).2,sub_le_iff_le_add.mp e⟩

end
end V88.Shift
