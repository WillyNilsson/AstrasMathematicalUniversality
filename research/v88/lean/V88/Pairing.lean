import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel

/-! A scalar matrix on copies of an arbitrary module, with pairings
taking values in another module. -/

namespace V88.Hyperbolic

open Finset Matrix

variable {R J V W : Type*} [CommRing R] [Fintype J]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

def act (A : Matrix J J R) (u : J → V) (i : J) : V := ∑ j, A i j • u j

def dot (B : V →ₗ[R] V →ₗ[R] W) (u v : J → V) := ∑ i, B (u i) (v i)

theorem compose (A D : Matrix J J R) (u : J → V) :
    act A (act D u) = act (A*D) u := by
  ext i
  simp only [act, Matrix.mul_apply, sum_smul, smul_sum, mul_smul]
  rw [sum_comm]

theorem reverse_act [DecidableEq J] (A : Matrix J J R) (h : Aᵀ * A = -1)
    (u : J → V) : act Aᵀ (act A u) = -u := by
  rw [compose, h]
  ext i
  simp [act, Matrix.one_apply, ite_smul]

theorem move (A : Matrix J J R) (B : V →ₗ[R] V →ₗ[R] W) (u v : J → V) :
    dot B (act A u) v = dot B u (act Aᵀ v) := by
  simp only [dot, act, Matrix.transpose_apply, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply]
  rw [sum_comm]

theorem anti [DecidableEq J] (A : Matrix J J R) (h : Aᵀ * A = -1)
    (B : V →ₗ[R] V →ₗ[R] W) (u v : J → V) :
    dot B (act A u) (act A v) = -dot B u v := by
  rw [move, reverse_act A h]
  simp [dot]

theorem act_add (A : Matrix J J R) (u v : J → V) :
    act A (u + v) = act A u + act A v := by
  ext i
  simp [act, smul_add, sum_add_distrib]

theorem act_sum (A D : Matrix J J R) (u : J → V) :
    act (A+D) u = act A u + act D u := by
  ext i
  simp [act, add_smul, sum_add_distrib]

theorem dot_add (B : V →ₗ[R] V →ₗ[R] W) (u v w : J → V) :
    dot B u (v + w) = dot B u v + dot B u w := by
  simp [dot, sum_add_distrib]

theorem add_dot (B : V →ₗ[R] V →ₗ[R] W) (u v w : J → V) :
    dot B (u + v) w = dot B u w + dot B v w := by
  simp [dot, sum_add_distrib]

end V88.Hyperbolic
