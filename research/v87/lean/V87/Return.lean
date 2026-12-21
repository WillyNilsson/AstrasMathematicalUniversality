import V87.Interface

/-!
A return implication. For an arbitrary implementation of OpenAI's reading
interface in its CAT(0) space, the refinement equations alone imply the
sharpened upper bound. No Alpöge et al. cone is needed in this direction.
-/

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.PeriodBounds.TemperatureCalibration
open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open scoped unitInterval

namespace V87

variable {P : Type*} [MetricSpace P]

/-- Comparison from any point of the segment from w to j. -/
private theorem via_segment [Schanuel.CAT.Space P] (x y w j : P)
    (hx : dist x w ^ 2 + dist x j ^ 2 = dist w j ^ 2)
    (hy : dist y w ^ 2 + dist y j ^ 2 = dist w j ^ 2) (s : I) :
    dist x y ^ 2 ≤ 2 * (1 - 2 * (s : ℝ)) * (dist x w ^ 2 + dist y w ^ 2) +
      4 * (s : ℝ) ^ 2 * dist w j ^ 2 := by
  let c := Schanuel.CAT.chord w j s
  have head := (sq_nonneg _).trans (Schanuel.CAT.cn x y Schanuel.CAT.halfTime c)
  rw [dist_comm c x, dist_comm c y, Schanuel.CAT.coe_halfTime] at head
  have a := Schanuel.CAT.cn w j s x
  have b := Schanuel.CAT.cn w j s y
  unfold c at head
  linear_combination 4 * head + 2 * a + 2 * b + 2 * (s : ℝ) * hx + 2 * (s : ℝ) * hy

/-- Two nested right triangles with a common hypotenuse. -/
theorem metric_pinch [Schanuel.CAT.Space P] (x y w j : P)
    (hx : dist x w ^ 2 + dist x j ^ 2 = dist w j ^ 2)
    (hy : dist y w ^ 2 + dist y j ^ 2 = dist w j ^ 2) :
    let T := dist w j ^ 2
    let A := dist x w ^ 2 + dist y w ^ 2
    T * dist x y ^ 2 + (A - T) ^ 2 ≤ T ^ 2 := by
  intro T A
  have ha : 0 ≤ A := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have ht : A ≤ 2 * T := by
    unfold A T; linarith [sq_nonneg (dist x j), sq_nonneg (dist y j)]
  rcases (sq_nonneg (dist w j)).eq_or_lt with z | pos
  · have eq : T = 0 := z.symm
    rw [eq] at ht
    rw [eq, show A = 0 by linarith]
    norm_num
  have hT : 0 < T := pos
  let s : I := ⟨A / (2 * T), div_nonneg ha (by positivity), (div_le_one (by positivity)).mpr ht⟩
  have cmp := via_segment x y w j hx hy s
  change dist x y ^ 2 ≤ 2 * (1 - 2 * (A / (2 * T))) * A +
    4 * (A / (2 * T)) ^ 2 * T at cmp
  field_simp at cmp
  linarith only [cmp]

section
-- The digit class is a local parameter in OpenAI's API.
set_option linter.concreteInstances false
variable [Digit] {Ω α β γ : Type} [Alphabet Ω] {t v : ℝ}
variable {r : ∀ {A : Type}, (Ω → A) → P}

private theorem reaches_step (hr : Reaches t v (@r)) (hv : 0 ≤ v)
    {f : Ω → α} {g : Ω → β} (fg : Refines f g) :
    dist (r f) (r g) ^ 2 = (t ^ 2 * v) * (shannon f - shannon g) := by
  have eq : (unif Ω).CE f g = shannon f - shannon g := by
    have same := shannon_eq (f := f ⊔ᵣ g) .fst ((Refines.refl f).pair fg)
    unfold shannon at *
    rw [Law.CE, same]
  rw [hr.across f g fg, mul_pow, Real.sq_sqrt (mul_nonneg hv (Law.CE_nonneg ..)), eq, mul_assoc]

/-- The upper bound returns to every CAT(0) realization of the original
interface. The normalization is t²v, including the zero case. -/
theorem pinch_reaches [Schanuel.CAT.Space P] (hr : Reaches t v (@r)) (hv : 0 ≤ v)
    {f : Ω → α} {g : Ω → β} {w : Ω → γ} (fw : Refines f w) (gw : Refines g w) :
    let T := shannon (f ⊔ᵣ g) - shannon w
    let M := shannon f + shannon g - shannon (f ⊔ᵣ g) - shannon w
    T * dist (r f) (r g) ^ 2 + t ^ 2 * v * M ^ 2 ≤ t ^ 2 * v * T ^ 2 := by
  intro T M
  let j := f ⊔ᵣ g
  have jf : Refines j f := .fst
  have jg : Refines j g := .snd
  have jw := jf.trans fw
  have d0 := reaches_step hr hv jw
  have a := reaches_step hr hv fw
  have b := reaches_step hr hv gw
  have ax := reaches_step hr hv jf
  have by_ := reaches_step hr hv jg
  have hx : dist (r f) (r w) ^ 2 + dist (r f) (r j) ^ 2 = dist (r w) (r j) ^ 2 := by
    rw [dist_comm (r w) (r j), dist_comm (r f) (r j), ax, a, d0]; ring
  have hy : dist (r g) (r w) ^ 2 + dist (r g) (r j) ^ 2 = dist (r w) (r j) ^ 2 := by
    rw [dist_comm (r w) (r j), dist_comm (r g) (r j), by_, b, d0]; ring
  have cmp := metric_pinch _ _ _ _ hx hy
  dsimp only at cmp
  rw [dist_comm (r w) (r j), d0, a, b] at cmp
  rcases (mul_nonneg (sq_nonneg t) hv).eq_or_lt with z | pos
  · have d : dist (r f) (r g) = 0 := by
      have u : r f = r w := dist_eq_zero.mp (sq_eq_zero_iff.mp (by rw [a, ← z, zero_mul]))
      have l : r g = r w := dist_eq_zero.mp (sq_eq_zero_iff.mp (by rw [b, ← z, zero_mul]))
      rw [u, l, dist_self]
    simp [d, ← z]
  apply le_of_mul_le_mul_left _ pos
  unfold T M
  unfold j at cmp
  linarith only [cmp]

end

end V87
