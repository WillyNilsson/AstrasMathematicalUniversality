import V88.BinaryCompact

/-! Compact selection with expanding sets of places and an increasing
objective. Boundedness at every finite level must be witnessed by a
single calibrated point. -/
namespace V88.OrderCut
open Set Finset Filter Topology

variable {X : Type*} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
  (f d : ℕ → X → ℝ)

def bill (j : ℕ) (x : X) := f j x + j*d j x

omit [TopologicalSpace X] in
theorem bill_inc (x : X) (fac : Monotone fun j => f j x)
    (nn : ∀ j, 0 ≤ d j x) (inc : Monotone fun i => d i x) :
    Monotone fun j => bill f d j x := by
  intro i j h
  exact add_le_add (fac h)
    (mul_le_mul (by exact_mod_cast h) (inc h) (nn _) (Nat.cast_nonneg _))

omit [TopologicalSpace X] in
theorem bounded (x : X) (fac : Monotone fun j => f j x)
    (nn : ∀ j, 0 ≤ d j x) (inc : Monotone fun i => d i x) (C : ℝ)
    (bnd : ∀ j, bill f d j x ≤ C) :
    (∀ j, f j x ≤ C) ∧ ∀ j, d j x = 0 := by
  have t (j) : f j x + (j:ℝ)*d j x ≤ C := bnd j
  constructor
  · intro j
    exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) (nn j))).trans (t j)
  intro j
  apply le_antisymm _ (nn j)
  by_contra! pos
  obtain ⟨n,hn⟩ := exists_nat_gt ((C-f 0 x)/d j x)
  have h := mul_le_mul (show (n:ℝ) ≤ (↑(max n j):ℝ) by exact_mod_cast le_max_left n j)
    (inc (le_max_right n j)) pos.le (Nat.cast_nonneg _)
  change (n:ℝ)*d j x ≤ (↑(max n j):ℝ)*d (max n j) x at h
  linarith [(div_lt_iff₀ pos).mp hn,t (max n j),fac (Nat.zero_le (max n j))]

include hk in
theorem levels (hf : ∀ j, Continuous (f j)) (hd : ∀ j, Continuous (d j))
    (fac : ∀ x ∈ K, Monotone fun i => f i x)
    (nn : ∀ x ∈ K, ∀ j, 0 ≤ d j x) (inc : ∀ x ∈ K, Monotone fun i => d i x)
    (C : ℝ) :
    (∀ j, ∃ x ∈ K, bill f d j x ≤ C) ↔
      ∃ x ∈ K, (∀ j, f j x ≤ C) ∧ ∀ j, d j x = 0 := by
  constructor
  · intro level
    let Z j := {x | bill f d j x ≤ C}
    have closed (j) : IsClosed (Z j) :=
      isClosed_le ((hf j).add (continuous_const.mul (hd j))) continuous_const
    have fin (s : Finset ℕ) : (K ∩ ⋂ i ∈ s, Z i).Nonempty := by
      obtain ⟨x,hx,p⟩ := level (s.sup id)
      refine ⟨x,hx,mem_iInter₂.mpr fun i hi => ?_⟩
      exact (bill_inc f d x (fac x hx) (nn x hx) (inc x hx)
        (Finset.le_sup (f := id) hi)).trans p
    obtain ⟨x,hx,hz⟩ := hk.inter_iInter_nonempty Z closed fin
    exact ⟨x,hx,bounded f d x (fac x hx) (nn x hx) (inc x hx) C (mem_iInter.mp hz)⟩
  rintro ⟨x,hx,fx,dx⟩ j
  exact ⟨x,hx,by simpa [bill,dx] using fx j⟩

end V88.OrderCut
