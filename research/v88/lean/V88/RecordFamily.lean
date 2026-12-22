import V88.StackTest
import Mathlib.Topology.Compactness.Compact

/-! Compact families may have different optimizers at different levels.
A uniform threshold can only persist on the maximizing geometric fiber. -/

namespace V88.Records

open Set Finset

theorem on_fiber {X : Type} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    (a : ℕ → X → ℝ) (d : X → ℝ) (ca : ∀ n, Continuous (a n)) (cd : Continuous d)
    (mono : ∀ x ∈ K, Antitone fun n => a n x)
    (nn : ∀ x ∈ K, 0 ≤ d x) (t : ℝ) :
    (∀ n : ℕ, ∃ x ∈ K, t ≤ a n x - (n+1:ℝ)*d x) ↔
      ∃ x ∈ K, d x = 0 ∧ ∀ n, t ≤ a n x := by
  constructor
  · intro test
    let Z (n : ℕ) := {x | t ≤ a n x - (n+1:ℝ)*d x}
    have closed (n) : IsClosed (Z n) :=
      isClosed_le continuous_const ((ca n).sub (continuous_const.mul cd))
    have fin (s : Finset ℕ) : (K ∩ ⋂ i ∈ s, Z i).Nonempty := by
      obtain ⟨x,hx,h⟩ := test (s.sup id)
      refine ⟨x,hx,mem_iInter₂.mpr ?_⟩
      intro i hi
      have hi' : i ≤ s.sup id := Finset.le_sup (f := id) hi
      have ht : (i : ℝ)+1 ≤ ((s.sup id : ℕ) : ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hi' 1
      exact h.trans (sub_le_sub (mono x hx hi') (mul_le_mul_of_nonneg_right ht (nn x hx)))
    obtain ⟨x,hx,hs⟩ := hk.inter_iInter_nonempty Z closed fin
    have h (n : ℕ) : t ≤ a n x - (n+1:ℝ)*d x := mem_iInter.mp hs n
    have hz : d x = 0 := by
      by_contra hn
      have hp := lt_of_le_of_ne (nn x hx) (Ne.symm hn)
      obtain ⟨n,ht⟩ := exists_nat_gt ((a 0 x-t)/d x)
      linarith [(div_lt_iff₀ hp).mp ht, mono x hx (Nat.zero_le n), h n]
    refine ⟨x,hx,hz,fun n => ?_⟩
    simpa [hz] using h n
  rintro ⟨x,hx,hz,h⟩ n
  exact ⟨x,hx,by simpa [hz] using h n⟩

end V88.Records
