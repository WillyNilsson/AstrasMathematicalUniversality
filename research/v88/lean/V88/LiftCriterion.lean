import V88.LiftCompact
import V88.LiftTrace

/-! A necessary and sufficient test for the order of two specified
functions to persist at every new input with a fixed factor. -/
namespace V88.LiftOrder
open Finset Real
noncomputable section

variable {X I : Type*} [Nonempty X] [Fintype I]

theorem finite_choice {f : X → ℝ} {g : I → X → ℝ} (a : Fuse f g)
    (test : ∀ x, ∃ i, g i x ≤ f x) : ∃ i, ∀ x, g i x ≤ f x := by
  by_contra! h
  have fail (i : I) : fails f g {i} := by
    obtain ⟨x,hx⟩ := h i
    exact ⟨x,g i x,hx,by simp⟩
  obtain ⟨x,t,hx,miss⟩ := finite a univ fail
  obtain ⟨i,hi⟩ := test x
  exact hx.not_ge ((miss i (by simp)).trans hi)

variable [Group I] {s : ℝ} (a b : I → X → ℝ) (W : X → ℝ)

def rates (s : ℝ) : Prop :=
  ∀ x, charge (W x) (fun i => b i x) ≤ s * charge (W x) (fun i => a i x)

def ordered (a b : I → X → ℝ) (s : ℝ) : Prop :=
  ∃ j, ∀ x, b j x ≤ s * a 1 x

variable (width : ∀ x, 0 < W x)

include width
omit [Nonempty X] in
theorem forward (hs : 1 ≤ s)
    (act : ∀ (i : I) x, ∃ y, a 1 y = a i x ∧ ∀ j, b j y = b (j*i) x)
    (h : ordered a b s) : rates a b W s := by
  obtain ⟨j,hj⟩ := h
  intro x
  rw [← permute _ (fun i => b i x) (Equiv.mulLeft j)]
  apply scale_charge (width x) hs
  intro i
  obtain ⟨y,ha,hb⟩ := act i x
  have le := hj y
  rw [ha,hb] at le
  exact le

omit [Nonempty X] in
theorem pointwise (hs : 1 ≤ s)
    (power : ∀ x (n : ℕ), ∃ y, W y = W x ∧ a 1 y = n*a 1 x ∧ ∀ i, b i y = n*b i x)
    (h : rates a b W s) (x : X) : ∃ i, b i x ≤ s * a 1 x := by
  by_contra! high
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun i => b i x) univ_nonempty
  have δ := sub_pos.mpr (high j)
  obtain ⟨n,hn⟩ := exists_nat_gt ((s * (W x * log (Fintype.card I)))/(b j x - s * a 1 x))
  obtain ⟨y,wy,ay,by'⟩ := power x n
  have min : (n:ℝ) * b j x ≤ charge (W y) (fun i => b i y) := by
    apply floor (width y)
    intro i
    rw [by']
    exact mul_le_mul_of_nonneg_left (hj i (mem_univ i)) (by positivity)
  have bd := (min.trans (h y)).trans
    (mul_le_mul_of_nonneg_left (ceiling (width y) (fun i => a i y) 1) (by linarith : 0 ≤ s))
  rw [wy,ay] at bd
  linarith only [bd,(div_lt_iff₀ δ).mp hn]

theorem criterion (hs : 1 ≤ s) (menu : Fuse (fun x => s*a 1 x) b)
    (act : ∀ (i : I) x, ∃ y, a 1 y = a i x ∧ ∀ j, b j y = b (j*i) x)
    (power : ∀ x (n : ℕ), ∃ y, W y = W x ∧ a 1 y = n*a 1 x ∧ ∀ i, b i y = n*b i x) :
    ordered a b s ↔ ∀ x,
      complete (W x) (fun i => b i x) - lacking (W x) (fun i => b i x) ≤
        s * (complete (W x) (fun i => a i x) - lacking (W x) (fun i => a i x)) := by
  simp_rw [difference]
  exact ⟨forward a b W width hs act,fun h => finite_choice menu
    (pointwise a b W width hs power h)⟩

end
end V88.LiftOrder
