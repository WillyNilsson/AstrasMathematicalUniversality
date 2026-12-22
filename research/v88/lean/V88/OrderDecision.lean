import V88.OrderCompact

/-! Only the answers to comparisons with a dense family of thresholds
are observed. The optimizing point is allowed to change at every test.
Uniformity in the auxiliary threshold matters in the lower bound. -/
namespace V88.OrderCut
open Set Filter Topology

variable {X G : Type*} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
  (f d : ℕ → X → ℝ) (Q R : ℕ → G → ℝ)

include hk in
theorem detect (ne : K.Nonempty) (hf : ∀ j, Continuous (f j)) (hd : ∀ j, Continuous (d j))
    (fac : ∀ x ∈ K, Monotone fun i => f i x)
    (nn : ∀ x ∈ K, ∀ j, 0 ≤ d j x) (inc : ∀ x ∈ K, Monotone fun i => d i x)
    (dense : ∀ a b : ℝ, 0 ≤ a → a < b → ∀ᶠ n in atTop, ∃ g, a < Q n g ∧ Q n g < b)
    (lower : ∀ j : ℕ, ∀ s : ℝ, 0 < s → s < 1 →
       ∀ᶠ n in atTop, ∀ g, ∃ x ∈ K, s*bill f d j x ≤ R n g)
    {N : ℕ} (upper : ∀ x ∈ K, (∀ j, d j x = 0) →
      ∀ n ≥ N, ∀ g, R n g ≤ f n x)
    {C : ℝ} (hc : 0 ≤ C) :
    (∀ n ≥ N, ∀ g, C < Q n g → R n g ≤ Q n g) ↔
      ∃ x ∈ K, (∀ j, f j x ≤ C) ∧ ∀ j, d j x = 0 := by
  constructor
  · intro test
    apply (levels hk f d hf hd fac nn inc C).mp
    intro j
    have cont : Continuous (bill f d j) := (hf j).add (continuous_const.mul (hd j))
    obtain ⟨y,hy,minim⟩ := hk.exists_isMinOn ne cont.continuousOn
    refine ⟨y,hy,?_⟩
    by_contra! h
    have pos := lt_of_le_of_lt hc h
    obtain ⟨s,hs,ls⟩ := exists_between (show C / bill f d j y < 1 from
      (div_lt_iff₀ pos).mpr (by simpa using h))
    have ps := lt_of_le_of_lt (div_nonneg hc pos.le) hs
    have b := (div_lt_iff₀ pos).mp hs
    obtain ⟨n,⟨g,lt,gt⟩,lo,hn⟩ :=
      ((dense _ _ hc b).and ((lower j s ps ls).and (eventually_ge_atTop N))).exists
    obtain ⟨x,hx,pay⟩ := lo g
    exact gt.not_ge ((mul_le_mul_of_nonneg_left (minim hx) ps.le).trans
      (pay.trans (test n hn g lt)))
  rintro ⟨x,hx,fx,dx⟩ n hn g h
  exact ((upper x hx dx n hn g).trans (fx n)).trans h.le

end V88.OrderCut
