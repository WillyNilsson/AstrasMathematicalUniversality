import V88.RankOneWord
import Mathlib.Tactic.LinearCombination

/-! A three-term relation on every contraction selects an additive
triple in the pure case. A sum of two different boundary points need
not be pure, even though it satisfies all the same linear equations. -/
namespace V88.WordTable

variable {K I : Type} [Field K] (x y z : I) (m : ℕ)

def relation (f : List I → K) :=
  ∀ w : List I, w.length = m → f (x::w) - f (y::w) + f (z::w) = 0

def powers (d : I → K) (w : List I) := (w.map d).prod

theorem line (f : List I → K) (i : I) (w : List I)
    (rot : cyclic f m) (hm : minors f m) (hw : w.length = m)
    (hv : f (i::w) ≠ 0) (lin : relation x y z m f) :
    ∃ (a : K) (d : I → K), d x - d y + d z = 0 ∧
      ∀ u : List I, u.length = m+1 → f u = a * powers d u := by
  obtain ⟨a,d,he⟩ := (iff_pure f m rot i w hw hv).mp hm
  refine ⟨a,d,?_,he⟩
  have g (j : I) : f (j::w) = (a*(w.map d).prod)*d j := by
    rw [he _ (by simp [hw]),List.map_cons,List.prod_cons]
    ring
  have ha : a*(w.map d).prod ≠ 0 := left_ne_zero_of_mul (g i ▸ hv :
    (a*(w.map d).prod)*d i ≠ 0)
  have e := lin w hw
  rw [g,g,g,← mul_sub,← mul_add] at e
  exact (mul_eq_zero.mp e).resolve_left ha

variable (b c : I → K) (s t : K)

def two (w : List I) := s * powers b w + t * powers c w

theorem linear_two (hb : b x - b y + b z = 0) (hc : c x - c y + c z = 0) :
    relation x y z m (two b c s t) := by
  intro w _
  simp only [two,powers,List.map_cons,List.prod_cons]
  rw [show b x = b y - b z from by linear_combination hb,
      show c x = c y - c z from by linear_combination hc]
  ring

theorem two_not_pure (bx : b x = 0) (by' : b y = 1) (cx : c x = 1) (cy : c y = 0)
    (hs : s ≠ 0) (ht : t ≠ 0) :
    ¬ minors (two b c s t) (m+1) := by
  intro h
  have e := h x y (List.replicate (m+1) x) (List.replicate (m+1) y) (by simp) (by simp)
  simp [two,powers,List.prod_replicate,bx,by',cx,cy,ht,hs] at e

end V88.WordTable
