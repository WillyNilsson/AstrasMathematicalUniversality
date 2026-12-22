import V88.Orthant
import Mathlib.Analysis.Real.Sqrt

/-! No stationarity is assumed. The distance may already be a weighted
sum of expected binary wire distances in units of log 2. -/
namespace V88.Shift
open Finset
noncomputable section

abbrev Point := ℝ × ℝ
abbrev Cost := Point → Point → ℝ

structure Cap (d : Cost) (s : ℝ) : Prop where
  mass : 0 ≤ s
  tri : ∀ a b c, d a c ≤ d a b + d b c
  upper : ∀ a b, d a b ≤ s * Real.sqrt ((a.1-b.1)^2+(a.2-b.2)^2)

def flip (d : Cost) : Cost := fun a b => d a.swap b.swap

def lossX (d : Cost) (s r x y : ℝ) :=
  2*s*r - d (x-r,y) (x+r,y)

def loss (d : Cost) (s r : ℝ) (a : Point) :=
  lossX d s r a.1 a.2 + lossX (flip d) s r a.2 a.1

def center (r : ℝ) (m i : ℕ) := (2*i+1-(m:ℝ))*r

variable {d : Cost} {s : ℝ}

theorem Cap.flipCap (h : Cap d s) : Cap (flip d) s where
  mass := h.mass
  tri a b c := h.tri a.swap b.swap c.swap
  upper a b := by simpa [flip,add_comm] using h.upper a.swap b.swap

theorem Cap.line (h : Cap d s) (a b y : ℝ) :
    d (a,y) (b,y) ≤ s * |a-b| := by
  simpa [Real.sqrt_sq_eq_abs] using h.upper (a,y) (b,y)

theorem Cap.monoX (h : Cap d s) {r R : ℝ} (hR : r ≤ R) (x y : ℝ) :
    lossX d s r x y ≤ lossX d s R x y := by
  have l := h.line (x-R) (x-r) y
  have u := h.line (x+r) (x+R) y
  rw [abs_of_nonpos (by linarith)] at l u
  unfold lossX
  linarith only [l,u,h.tri (x-R,y) (x-r,y) (x+R,y),h.tri (x-r,y) (x+r,y) (x+R,y)]

theorem Cap.mono (h : Cap d s) {r R : ℝ} (hR : r ≤ R) (a : Point) :
    loss d s r a ≤ loss d s R a :=
  add_le_add (h.monoX hR _ _) (h.flipCap.monoX hR _ _)

theorem Cap.zero_le (h : Cap d s) {r : ℝ} (hr : 0 ≤ r) (a : Point) :
    0 ≤ loss d s r a := by
  refine le_trans ?_ (h.mono hr a)
  unfold loss lossX
  simpa using add_nonneg (show -d (a.1,a.2) (a.1,a.2) ≥ 0 by
    simpa using h.line a.1 a.1 a.2) (show -flip d (a.2,a.1) (a.2,a.1) ≥ 0 by
    simpa using h.flipCap.line a.2 a.2 a.1)

theorem Cap.chain (h : Cap d s) (a b : Point) (f : ℕ → Point) (m : ℕ) :
    d a b ≤ d a (f 0) + (∑ i ∈ range m, d (f i) (f (i+1))) + d (f m) b := by
  induction m generalizing b with
  | zero => simpa using h.tri a (f 0) b
  | succ m ih =>
    rw [sum_range_succ]
    linarith only [ih (f (m+1)),h.tri a (f (m+1)) b]

theorem Cap.strip (h : Cap d s) (r y : ℝ) (m : ℕ) :
    (∑ i ∈ range m, lossX d s r (center r m i) y) ≤ lossX d s (m*r) 0 y := by
  let f (i : ℕ) : Point := ((2*i-(m:ℝ))*r,y)
  have he (i : ℕ) : lossX d s r (center r m i) y =
      2*s*r - d (f i) (f (i+1)) := by
    simp only [lossX,center,f,Nat.cast_succ]
    ring_nf
  simp only [he,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  simp only [lossX,zero_sub,zero_add]
  have z (x : ℝ) : d (x,y) (x,y) ≤ 0 := by simpa using h.line x x y
  have c := h.chain (-(m*r),y) (m*r,y) f m
  rw [show f 0 = (-(m*r),y) by simp [f],
      show f m = (m*r,y) by unfold f; congr 1; ring] at c
  linarith only [c,z (m*r),z (-(m*r))]

end
end V88.Shift
