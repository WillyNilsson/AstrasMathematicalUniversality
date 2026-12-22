import V88.Pairing

/-! A triangular correction with Gram sum I + 11ᵀ, valid in
characteristic two as well. -/

namespace V88.Hyperbolic

open Finset Matrix

variable {R J V W : Type*} [CommRing R] [Fintype J] [LinearOrder J]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

def K (R J : Type*) [CommRing R] [LinearOrder J] : Matrix J J R :=
  Matrix.of fun i j => if j ≤ i then 1 else 0

def total {J V : Type*} [Fintype J] [AddCommGroup V] (v : J → V) : V := ∑ j, v j

omit [Fintype J] in
theorem tri :
    (K R J)ᵀ + K R J = 1 + Matrix.of (fun _ _ : J => (1:R)) := by
  ext i j
  rcases lt_trichotomy i j with h|h|h
  · simp [K, h.ne, h.le, h.not_ge]
  · subst j; simp [K]
  · simp [K, h.ne', h.le, h.not_ge]

omit [LinearOrder J] in
theorem total_add (u v : J → V) : total (u + v) = total u + total v := by
  simp [total, sum_add_distrib]

theorem tri_act (v : J → V) :
    act (K R J)ᵀ v + act (K R J) v = v + fun _ => total v := by
  rw [← act_sum, tri, act_sum]
  ext i
  simp [act, Matrix.one_apply, ite_smul, total]

omit [LinearOrder J] in
theorem dot_const (B : V →ₗ[R] V →ₗ[R] W) (u : J → V) (z : V) :
    dot B u (fun _ => z) = B (total u) z := by
  simp [dot, total]

omit [LinearOrder J] in
theorem const_dot (B : V →ₗ[R] V →ₗ[R] W) (u : J → V) (z : V) :
    dot B (fun _ => z) u = B z (total u) := by
  simp [dot, total]

theorem correction (B : V →ₗ[R] V →ₗ[R] W) (u v : J → V) :
    dot B (act (K R J) u) v + dot B u (act (K R J) v) =
    dot B u v + B (total u) (total v) := by
  rw [move, ← dot_add, tri_act, dot_add, dot_const]

end V88.Hyperbolic
