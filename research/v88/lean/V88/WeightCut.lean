import V88.WeightRound
import Mathlib.Topology.Order.Compact

/-! A complete threshold test on integer products. Any unbounded
set of lengths suffices for the backward direction. -/
namespace V88.Stable
open Set V88.Stable.Tree
noncomputable section

variable {ι Ω : Type*} [Fintype ι] [TopologicalSpace Ω] [CompactSpace Ω]
  {d : Ω → ℝ → ι → ℝ} {a f : ι → ℝ} {t : Tree ι}

def probe (d : Ω → ℝ → ι → ℝ) (a : ι → ℝ) (n : ℕ) (p : Ω) (r : ℝ) :=
  bill a n (d p r)

theorem direct (ok : smooth t) (inc : ∀ p i, Rising (fun r => d p r i))
    (nn : ∀ p r, 0 < r → ∀ i, 0 ≤ d p r i)
    (cont : ∀ i r, 0 < r → Continuous (fun p => d p r i))
    (pos : ∀ i, 0 ≤ a i) (eq : ∀ u, charge f u t = ∑ i, a i*u i)
    {C : ℝ} (test : Achievable (fun p => branch f t (d p)) C) :
    ∃ p, ∀ n : ℕ, Below (probe d a n p) ((n+overhead a)*C) := by
  obtain ⟨p,hp⟩ := (optimize f ok inc cont C).mp test
  refine ⟨p,fun n r pr => (relative pos n _ (nn p r pr)).2.trans ?_⟩
  rw [← eq]
  exact mul_le_mul_of_nonneg_left (hp r pr) (add_nonneg (Nat.cast_nonneg _) (over_nonneg pos))

theorem back (ok : smooth t) (nn : ∀ p r, 0 < r → ∀ i, 0 ≤ d p r i)
    (cont : ∀ i r, 0 < r → Continuous (fun p => d p r i))
    (pos : ∀ i, 0 ≤ a i) (eq : ∀ u, charge f u t = ∑ i, a i*u i)
    {C : ℝ} (test : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
       Achievable (probe d a n) ((n+overhead a)*C)) :
    Achievable (fun p => branch f t (d p)) C := by
  intro r pr
  obtain ⟨_,_,u⟩ := test 0
  obtain ⟨x,_⟩ := u r pr
  obtain ⟨p,_,low⟩ := isCompact_univ.exists_isMinOn ⟨x,mem_univ x⟩
    (branch_continuous f ok cont pr).continuousOn
  refine ⟨p,?_⟩
  by_contra! h
  obtain ⟨N,v⟩ := exists_nat_gt (overhead a*C/(branch f t (d p) r-C))
  obtain ⟨n,ln,g⟩ := test N
  obtain ⟨q,hq⟩ := g r pr
  have z : overhead a*C < n*(branch f t (d p) r-C) := by
    exact (div_lt_iff₀ (sub_pos.mpr h)).mp (v.trans_le (by exact_mod_cast ln))
  have b := (relative pos n _ (nn q r pr)).1.trans hq
  rw [← eq] at b
  have mid : branch f t (d p) r ≤ charge f (d q r) t :=
    (low (mem_univ q)).trans (upper _ _ pr _)
  linarith [mul_le_mul_of_nonneg_left mid (Nat.cast_nonneg n)]

end
end V88.Stable
