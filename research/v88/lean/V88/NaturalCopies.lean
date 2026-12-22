import V88.Converter

/-! The transformation on a subgroup of assignments restricts
site-by-site. Only linearity of the reading maps is needed. -/

namespace V88.Hyperbolic

open Finset Matrix

variable {R J V D : Type*} [CommRing R] [Fintype J] [LinearOrder J]
    [AddCommGroup V] [Module R V] [AddCommGroup D] [Module R D]

def read (r : V →ₗ[R] D) (x : Copies J V) : Copies J D :=
  (r x.1, fun j => r (x.2.1 j), fun j => r (x.2.2 j))

omit [Fintype J] [LinearOrder J] in
theorem read_add (r : V →ₗ[R] D) (x y : Copies J V) :
    read r (x+y) = read r x + read r y := by
  ext <;> simp [read]

omit [LinearOrder J] in
theorem read_act (A : Matrix J J R) (r : V →ₗ[R] D) (u : J → V) :
    (fun j => r (act A u j)) = act A (fun j => r (u j)) := by
  ext i
  simp [act]

theorem read_mid (r : V →ₗ[R] D) (x : Copies J V) :
    (fun j => r (mid R x j)) = mid R (read r x) := by
  ext i
  simp [read, mid, act]

theorem natural (A : Matrix J J R) (r : V →ₗ[R] D) (x : Copies J V) :
    read r (convert A x) = convert A (read r x) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [read, convert, total]
  · ext i
    have e := congrFun (read_mid r x) i
    change r (mid R x i + x.2.2 i) = mid R (read r x) i + r (x.2.2 i)
    rw [map_add, e]
  · exact (read_act A r (mid R x)).trans (congrArg (act A) (read_mid r x))

end V88.Hyperbolic
