import V87.Dual

/-!
Arbitrary finite lists of available laws. The least additive error
against all rewards is the least total information about the choice
of law revealed by the separate outputs. Includes the special case
of a single uniform sample.
-/

open Function Finset
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open scoped Classical

noncomputable section

namespace V87.Menu

variable {α T ι : Type} [Fintype ι] {B : ι → Type} (F : ∀ j, α → B j)
  (d : ι → ℝ) (p : T → Law α)

def objective (μ : Law α) := ∑ j, d j * μ.H (F j)

def leakage (ρ : Law T) :=
  ∑ j, d j * (ρ.addVar p).MI (F j ∘ Prod.snd) Prod.fst

theorem difference (ρ : Law T) :
    leakage F d p ρ = objective F d (ρ.bind p) - ρ.avg (fun z => objective F d (p z)) := by
  simp only [leakage, objective, Law.MI_eq, Law.CE_addVar, ← Law.H_map, Law.map_snd_addVar,
    comp_apply, Law.avg_sum, Law.avg_const_mul, mul_sub, sum_sub_distrib]

variable [Fintype α] [Finite T]

/-- At every individual law and every tolerance, including equality.
The witness on the right is independent of the reward. -/
theorem threshold (μ : Law α) (h : ∃ ρ : Law T, ρ.bind p = μ) (δ : ℝ) :
    (∀ c : α → ℝ, ∃ z, Sampling.value F d c μ - δ ≤ Sampling.value F d c (p z)) ↔
      ∃ ρ : Law T, ρ.bind p = μ ∧ leakage F d p ρ ≤ δ := by
  have eq := conserve p (fun z => objective F d (p z)) μ h (objective F d μ - δ)
  simp only [Sampling.value, add_sub_right_comm]
  refine eq.trans (exists_congr fun ρ => and_congr_right fun he => ?_)
  rw [difference, he, sub_le_comm]

variable (Ω : Type) [Fintype Ω] [Nonempty Ω]

def empirical (z : Ω → α) := (Law.uniform Ω).map z

omit [Fintype α] in
theorem feasible (μ : Law α) :
    ∃ ρ : Law (Ω → α), ρ.bind (empirical Ω) = μ := by
  refine ⟨μ.map (fun x _ => x), Law.ext_avg fun f => ?_⟩
  rw [Law.avg_bind, Law.avg_map]
  simp [empirical]

/-- Sharp characterization of simultaneous finite sampling. -/
theorem sampling_iff (μ : Law α) (δ : ℝ) :
    (∀ c : α → ℝ, ∃ z : Ω → α,
      Sampling.value F d c μ - δ ≤ Sampling.value F d c ((Law.uniform Ω).map z)) ↔
      ∃ ρ : Law (Ω → α), ρ.bind (empirical Ω) = μ ∧
        leakage F d (empirical Ω) ρ ≤ δ :=
  threshold F d _ μ (feasible Ω μ) δ

theorem leakage_bound (μ : Law α) (hd : ∀ j, 0 ≤ d j) :
    ∃ ρ : Law (Ω → α), ρ.bind (empirical Ω) = μ ∧
      leakage F d (empirical Ω) ρ ≤ Sampling.penalty Ω F d μ := by
  rw [← sampling_iff]
  intro c
  obtain ⟨z, _, h⟩ := Sampling.round Ω F d c μ hd
  exact ⟨z, h⟩

end V87.Menu
