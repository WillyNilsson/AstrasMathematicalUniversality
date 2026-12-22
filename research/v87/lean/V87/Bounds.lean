import V87.Radial

/-!
Interval for the residual cost of reading G from F. Here h = H(G | F),
q = H(G), t is the joint entropy after a common part W has been removed,
and m is the mutual information left after removing W.
-/

open Real

namespace V87

structure Bounds (h q t m k : ℝ) : Prop where
  lower : h ≤ k
  scale : k ≤ √(q * h)
  pinch : 2 * t * (k - h) ≤ m * (t - m)

namespace Bounds

variable {h q t m k l : ℝ}

theorem saturated (a : Bounds h q t m k) (h0 : 0 ≤ h) (ht : h ≤ t) (hm : m = 0) : k = h := by
  apply le_antisymm _ a.lower
  by_cases pos : 0 < t
  · have cmp := a.pinch
    rw [hm, zero_mul] at cmp
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right cmp (by positivity))
  · have hh : h = 0 := by linarith
    simpa [hh] using a.scale

theorem zero_iff (a : Bounds h q t m k) (hh : 0 ≤ h) : k = 0 ↔ h = 0 := by
  constructor
  · intro z
    exact le_antisymm (a.lower.trans_eq z) hh
  · intro z
    exact le_antisymm (by simpa [z] using a.scale) (by simpa [z] using a.lower)

/-- The costs may differ by at most one eighth of the residual joint
entropy. At t = 0 both must vanish. -/
theorem compare (a : Bounds h q t m k) (b : Bounds h q t m l) (hh : 0 ≤ h) (ht : h ≤ t) :
    8 * |k - l| ≤ t := by
  rcases (hh.trans ht).eq_or_lt with z | pos
  · have hz : h = 0 := by linarith
    simp [(a.zero_iff hh).mpr hz, (b.zero_iff hh).mpr hz, ← z]
  have ka : 8 * (k - h) ≤ t := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [a.pinch, sq_nonneg (t - 2 * m)]
  have lb : 8 * (l - h) ≤ t := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [b.pinch, sq_nonneg (t - 2 * m)]
  rcases le_total k l with le | le
  · rw [abs_of_nonpos (sub_nonpos.mpr le)]; linarith [a.lower]
  · rw [abs_of_nonneg (sub_nonneg.mpr le)]; linarith [b.lower]

theorem quarter (a : Bounds h q t m k) (hh : 0 ≤ h) (hq : 0 ≤ q) :
    4 * (k - h) ≤ q := by
  have cmp : 4 * √(q * h) ≤ q + 4 * h := by
    rw [sqrt_mul hq]
    linarith only [sq_nonneg (√q - 2 * √h), Real.sq_sqrt hq, Real.sq_sqrt hh]
  linarith [a.scale]

end Bounds
end V87
