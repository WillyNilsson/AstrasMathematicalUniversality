import V87.Profiles

/-!
One symmetric variation step for maps to any OAI CAT space. The
subtraction is the exact scalar cost of changing the separation.
No hypotheses about Sobolev spaces or smooth targets occur here.
-/

open OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval NNReal

namespace V87

variable {P : Type*} [MetricSpace P] [Space P]

private theorem corners (a b c d : P) (s t : I) :
    dist (chord a b s) (chord c d t) ^ 2 ≤
      (1 - (s : ℝ)) * ((1 - (t : ℝ)) * dist a c ^ 2 + t * dist a d ^ 2) +
      s * ((1 - (t : ℝ)) * dist b c ^ 2 + t * dist b d ^ 2) -
      (1 - (s : ℝ)) * s * dist a b ^ 2 - (1 - (t : ℝ)) * t * dist c d ^ 2 := by
  have h := cn a b s (chord c d t)
  rw [dist_comm, dist_comm (chord c d t) a, dist_comm (chord c d t) b] at h
  have h₀ : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
  have h₁ : 0 ≤ (s : ℝ) := s.2.1
  linear_combination h + (1 - (s : ℝ)) * cn c d t a + (s : ℝ) * cn c d t b

theorem variation (a b c d : P) (s t : I) :
    let r := dist a b
    let u := dist c d
    dist (chord a b s) (chord c d t) ^ 2 + dist (chord b a s) (chord d c t) ^ 2 ≤
      dist a c ^ 2 + dist b d ^ 2 + 1/2 *
        ((((1 - 2 * (s : ℝ)) * r - (1 - 2 * (t : ℝ)) * u)) ^ 2 - (r - u) ^ 2) := by
  dsimp only
  have f := corners a b c d s t
  have g := corners b a d c s t
  rw [dist_comm b a, dist_comm d c] at g
  have h := cross_le a b c d
  unfold cross at h
  have hs : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
  have ht : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have as : 0 ≤ (s : ℝ) := s.2.1
  have at' : 0 ≤ (t : ℝ) := t.2.1
  linear_combination f + g + 2 * ((1 - (s : ℝ)) * t + (1 - (t : ℝ)) * s) * h

namespace Profiles

theorem later {a b : Ray P} (ha : a.speed = 1) (hb : b.speed = 1)
    (o : a 0 = b 0) {s t : ℝ≥0} (st : s ≤ t) (sym : f a b s = f b a s) :
    let r := 2 * (s : ℝ) - f a b s
    r ^ 2 + 2 * ((t : ℝ) - s) * r ≤ dist (a s) (b s) * dist (a t) (b t) := by
  dsimp only
  have x := cross_le (a s) (b s) (a t) (b t)
  have st' := sub_nonneg.mpr (show (s : ℝ) ≤ t from st)
  rw [cross, Ray.dist_eq, Ray.dist_eq, NNReal.dist_eq, abs_sub_comm, abs_of_nonneg st', ha, hb] at x
  have h := lower a b hb s t
  have g := lower b a ha s t
  rw [← sym] at g
  have z : 0 ≤ (s : ℝ) + t - f a b s := by
    have e := (regular ha hb (show (0 : ℝ≥0) ≤ s from bot_le)).2
    have h₀ : f a b 0 = 0 := by
      rw [← NNReal.coe_zero, evaluate, o, b.bus_ray]
      simp
    rw [NNReal.coe_zero, h₀] at e
    linarith only [st', e]
  linarith only [x, pow_le_pow_left₀ z h 2, pow_le_pow_left₀ z g 2]

end Profiles
end V87
