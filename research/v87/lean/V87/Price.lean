import V87.Bounds

open Function Finset Real Discrete
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open OAI.NumberTheory.Transcendence.Schanuel.CAT
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open scoped NNReal Alphabet

namespace V87.Wire
open OAI.NumberTheory.Transcendence.PeriodBounds.TemperatureCalibration

set_option linter.concreteInstances false

variable [Digit] (A : Arena) {Ω B α β γ : Type} [Alphabet Ω]

/-- Residual cost of the target g after reading f. The second term is
the signed Busemann entropy in the upstream API. -/
noncomputable def cost (f : Ω → α) (g : Ω → β) :=
  shannon g + Arena.entropy (A.read f 1) g

/-- All reading rays in the Arena meet the equal-time contract. -/
theorem full_reaches {t : ℝ} (ht : 0 ≤ t) :
    Reaches (X := Ω) t 1 (P := A Ω) (fun {_} f => A.read f t) := by
  apply Reaches.route ht
  intro X Y f g h
  rw [A.dist_read_of_refines h ht, one_mul]

theorem cost_lower (f : Ω → α) (g : Ω → β) :
    shannon (f ⊔ᵣ g) - shannon f ≤ cost A f g := by
  have cmp := (A.readRay g).dist_sq_upper (A.read f 1) 1
  have zero := A.dist_read_sq f (show (0 : ℝ) ≤ 1 from zero_le_one) le_rfl
  rw [A.read_zero, sub_zero, one_pow, one_mul] at zero
  rw [Arena.readRay_apply, Arena.readRay_apply, NNReal.coe_one, NNReal.coe_zero, A.read_zero,
    zero, Arena.readRay_speed, one_mul, sq_sqrt (shannon_nonneg _)] at cmp
  change _ ≤ shannon g + (A.readRay g).bus (A.read f 1)
  linarith [lower A f g]

private theorem ray_bound (f : Ω → α) (g : Ω → β) {a b : ℝ} (ha : 0 ≤ a)
    (bound : ∀ t : ℝ≥0, a * dist (A.read f t) (A.read g t) ^ 2 ≤ (t : ℝ) ^ 2 * b) :
    a * (shannon f - shannon g + 2 * cost A f g) ≤ b := by
  have h := radial (A.readRay f) (A.readRay g) (by simp) ha bound
  rw [Arena.readRay_speed, Arena.readRay_speed, sq_sqrt (shannon_nonneg _),
    sq_sqrt (shannon_nonneg _), Arena.readRay_apply, NNReal.coe_one] at h
  change a * (shannon f - shannon g + 2 * (shannon g + (A.readRay g).bus (A.read f 1))) ≤ b
  linarith

theorem cost_nested {f : Ω → α} {g : Ω → β} (fg : Refines f g) : cost A f g = 0 := by
  have ub := ray_bound A f g zero_le_one (b := shannon f - shannon g)
    (fun t => by rw [one_mul]; exact (A.dist_read_of_refines fg t.2).le)
  have lb := cost_lower A f g
  rw [shannon_eq (f := f ⊔ᵣ g) .fst ((Refines.refl f).pair fg)] at lb
  linarith

theorem cost_scale (f : Ω → α) (g : Ω → β) :
    cost A f g ≤ √(shannon g * (shannon (f ⊔ᵣ g) - shannon f)) := by
  let j := f ⊔ᵣ g
  have eqn := cost_nested A (f := j) (g := g) .snd
  change shannon g + (A.readRay g).bus (A.read j 1) = 0 at eqn
  have delta := (A.readRay g).bus_sub_le (A.read f 1) (A.read j 1)
  have d : dist (A.read f 1) (A.read j 1) = √(shannon j - shannon f) := by
    have eq : dist (A.read j 1) (A.read f 1) ^ 2 = 1 ^ 2 * (shannon j - shannon f) :=
      A.dist_read_of_refines (.fst : Refines j f) zero_le_one
    rw [dist_comm, ← sqrt_sq dist_nonneg, eq, one_pow, one_mul]
  rw [Arena.readRay_speed, d] at delta
  change shannon g + (A.readRay g).bus (A.read f 1) ≤ √(shannon g * (shannon j - shannon f))
  rw [Real.sqrt_mul (shannon_nonneg g)]
  linarith

/-- One-sided bounds on the Busemann cost, including the contribution
of an arbitrary common deterministic statistic w. -/
theorem bounds {f : Ω → α} {g : Ω → β} {w : Ω → γ} (fw : Refines f w) (gw : Refines g w) :
    Bounds (shannon (f ⊔ᵣ g) - shannon f) (shannon g) (shannon (f ⊔ᵣ g) - shannon w)
      (shannon f + shannon g - shannon (f ⊔ᵣ g) - shannon w) (cost A f g) := by
  refine ⟨cost_lower A f g, cost_scale A f g, ?_⟩
  let T := shannon (f ⊔ᵣ g) - shannon w
  let M := shannon f + shannon g - shannon (f ⊔ᵣ g) - shannon w
  have pos : 0 ≤ T := sub_nonneg.mpr (shannon_mono ((Refines.fst (g := g)).trans fw))
  have cap (t : ℝ≥0) : T * dist (A.read f t) (A.read g t) ^ 2 ≤ (t : ℝ) ^ 2 * (T ^ 2 - M ^ 2) := by
    have le := pinch_reaches (full_reaches A t.2) zero_le_one fw gw
    change T * dist (A.read f t) (A.read g t) ^ 2 + (t : ℝ) ^ 2 * 1 * M ^ 2 ≤
      (t : ℝ) ^ 2 * 1 * T ^ 2 at le
    linarith only [le]
  have bd := ray_bound A f g pos cap
  unfold T M at bd
  linarith only [bd]

end V87.Wire
