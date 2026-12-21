import V87.Cost
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic

/-!
A family of squared distances on finite observations. Each finite source can
have its own metric realization. We use the CAT(0) definition and polarization
lemmas from openai/math. No linear representation of the points is required.
-/

open Function Finset Discrete Real
open OAI.NumberTheory.Transcendence.Schanuel

namespace V87

universe u

/-- Refinements have an upper bound and duplication doubles squared distance. The realization has a distinguished
origin and a centre. Heights, and distances to the centre, are exact.
The distance from the centre to *every* reading is half the distance from
the empty to the complete reading. -/
structure Measurements where
  On : Type → Prop
  prod : ∀ {Ω Λ : Type}, On Ω → On Λ → On (Ω × Λ)
  D : ∀ {Ω α β : Type} [Fintype Ω] [Nonempty Ω], (Ω → α) → (Ω → β) → ℝ
  nested : ∀ {Ω α β : Type} [Fintype Ω] [Nonempty Ω] {f : Ω → α} {g : Ω → β},
    On Ω → g.FactorsThrough f → D f g ≤ univ.entropy f - univ.entropy g
  pull : ∀ {Ω Λ α β : Type} [Fintype Ω] [Nonempty Ω] [Fintype Λ] [Nonempty Λ]
    {l : Λ → Ω}, On Ω → On Λ → IsBalanced l → ∀ (f : Ω → α) (g : Ω → β), D (f ∘ l) (g ∘ l) = D f g
  double : ∀ {Ω α β : Type} [Fintype Ω] [Nonempty Ω], On Ω → ∀ (f : Ω → α) (g : Ω → β),
    D (Prod.map f f) (Prod.map g g) = 2 * D f g
  realize : ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω], On Ω →
    ∃ (P : Type u) (_ : MetricSpace P) (_ : CAT.Space P) (o m : P)
      (r : ∀ {A : Type}, (Ω → A) → P),
      (∀ {A B : Type} (f : Ω → A) (g : Ω → B), D f g = dist (r f) (r g) ^ 2) ∧
      (∀ {A : Type} (f : Ω → A), dist (r f) o ^ 2 = univ.entropy f) ∧
      (∀ {A : Type} (f : Ω → A), 4 * dist (r f) m ^ 2 = log (Fintype.card Ω))

/-- The case with all finite sources, needed for the single-rectangle criterion. -/
structure Readings extends Measurements.{u} where
  covers : ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω], On Ω

namespace Measurements

variable (R : Measurements.{u}) {Ω Λ α β γ η : Type} [Fintype Ω] [Nonempty Ω]
  [Fintype Λ] [Nonempty Λ]

theorem symm (s : R.On Ω) (f : Ω → α) (g : Ω → β) : R.D f g = R.D g f := by
  obtain ⟨P, _, _, _, _, _, d, _⟩ := R.realize Ω s
  rw [d, d, dist_comm]

/-- The quadrilateral comparison used below is part of the CAT(0) theory. -/
private theorem four {P : Type*} [MetricSpace P] [CAT.Space P] (x y b c : P) :
    dist x c ^ 2 + dist y b ^ 2 ≤
      dist x y ^ 2 + dist b c ^ 2 + dist x b ^ 2 + dist y c ^ 2 := by
  have cmp := CAT.cross_le x y b c
  rw [CAT.cross] at cmp
  linarith [sq_nonneg (dist x y - dist b c)]

theorem joint (s : R.On Ω) (f : Ω → α) (g : Ω → β) :
    R.D f g ≤ univ.entropy (fun t => (f t, g t)) := by
  let j := fun t => (f t, g t)
  have a := R.nested (f := j) (g := f) s fun _ _ h => congrArg Prod.fst h
  have b := R.nested (f := j) (g := g) s fun _ _ h => congrArg Prod.snd h
  obtain ⟨P, _, _, o, _, r, d, h, _⟩ := R.realize Ω s
  have cmp := four (r f) (r j) o (r g)
  rw [h, h, dist_comm (r f) (r j), dist_comm o (r g), h, ← d, ← d, ← d] at cmp
  change _ ≤ univ.entropy j
  linarith

theorem upper (s : R.On Ω) (f : Ω → α) (g : Ω → β) : R.D f g ≤ univ.entropy f + univ.entropy g := by
  exact (R.joint s f g).trans (entropy_prod_eq.trans_le (add_le_add le_rfl condEntropy_le_entropy))

/-- If two readings are a diameter apart, their midpoint is the centre.
The sum of squared distances to them is at least the squared diameter. -/
theorem diameter (s : R.On Ω) {f : Ω → α} {g : Ω → β} (fg : R.D f g = log (Fintype.card Ω))
    (z : Ω → γ) : R.D f g ≤ R.D z f + R.D z g := by
  obtain ⟨P, _, _, _, m, r, d, _, sphere⟩ := R.realize Ω s
  have cm := CAT.cn (r f) (r g) CAT.halfTime m
  rw [dist_comm m (r f), dist_comm m (r g), CAT.coe_halfTime, ← d, fg] at cm
  have mid : m = CAT.chord (r f) (r g) CAT.halfTime := by
    apply dist_eq_zero.mp
    nlinarith only [cm, sphere f, sphere g]
  have cz := CAT.cn (r f) (r g) CAT.halfTime (r z)
  rw [← mid, CAT.coe_halfTime, ← d, ← d, ← d] at cz
  linarith [sphere z]

/-- A coarsening of one end of a diameter is orthogonal to the other. -/
theorem coarsen (s : R.On Ω) {f : Ω → α} {g : Ω → β}
    (fg : R.D f g = log (Fintype.card Ω))
    (add : log (Fintype.card Ω) = univ.entropy f + univ.entropy g) {z : Ω → γ}
    (sub : z.FactorsThrough f) : R.D z g = univ.entropy z + univ.entropy g := by
  have h := R.diameter s fg z
  rw [R.symm s z f] at h
  exact le_antisymm (R.upper s z g) (by linarith [R.nested s sub])

/-- An elementary way to compare three readings, without taking square roots. -/
theorem triangle (s : R.On Ω) (f : Ω → α) (g : Ω → β) (z : Ω → γ) : R.D f g ≤ 2 * (R.D f z + R.D g z) := by
  obtain ⟨P, _, _, _, _, r, d, _⟩ := R.realize Ω s
  rw [d, d, d, dist_comm (r g) (r z)]
  have td := pow_le_pow_left₀ dist_nonneg (dist_triangle (r f) (r z) (r g)) 2
  linarith [sq_nonneg (dist (r f) (r z) - dist (r z) (r g))]

/-- Polarization with one endpoint fixed. -/
theorem change (s : R.On Ω) (g : Ω → β) (f : Ω → α) (b : Ω → γ) :
    (univ.entropy f - R.D f g - (univ.entropy b - R.D b g)) ^ 2 ≤
      4 * univ.entropy g * R.D f b := by
  obtain ⟨P, _, _, o, _, r, d, h, _⟩ := R.realize Ω s
  have bd := sq_le_sq' (show -(dist (r g) o * dist (r f) (r b)) ≤ CAT.cross (r g) o (r f) (r b)
      from (abs_le.mp (CAT.abs_cross_le ..)).1)
    (CAT.cross_le (r g) o (r f) (r b))
  rw [CAT.cross, dist_comm (r g) (r b), dist_comm (r g) (r f), dist_comm o (r f),
    dist_comm o (r b), mul_pow, h, h, h, ← d, ← d, ← d] at bd
  linarith only [bd]

/-- The form of the quadrilateral inequality needed by the two bins. -/
theorem compare (s : R.On Ω) (x : Ω → α) (y : Ω → β) (b : Ω → γ) (c : Ω → η)
    (left : R.D y b = univ.entropy y + univ.entropy b)
    (right : R.D x c = univ.entropy x + univ.entropy c) :
    (univ.entropy x - R.D x b) + (univ.entropy y - R.D y c) ≤ R.D x y := by
  obtain ⟨P, _, _, _, _, r, d, _⟩ := R.realize Ω s
  have cmp := four (r x) (r y) (r b) (r c)
  simp only [← d] at cmp
  linarith [R.upper s b c]

end Measurements
end V87
