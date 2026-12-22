import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Division-free vertical duals. Reducing the whole array to the identity
keeps all successive adjugates nonsingular. The two-slot contraction
identity is simultaneous in both horizontal indices. -/

noncomputable section

open Matrix

namespace V88.Dual

variable {H V R S : Type*} [CommRing R] [CommRing S]

abbrev Array4 (H V R : Type*) := Matrix (H × V) (H × V) R

def vertical (A : Array4 H V R) : Array4 H V R :=
  Matrix.of fun i j => A (i.1,j.2) (j.1,i.2)

theorem vertical_map [Fintype H] [Fintype V] [DecidableEq H] [DecidableEq V] (f : R →+* S) (A : Array4 H V R) :
    f.mapMatrix (vertical A) = vertical (f.mapMatrix A) := by
  ext ⟨_,_⟩ ⟨_,_⟩
  rfl

variable [DecidableEq H] [DecidableEq V]

theorem vertical_one : vertical (1 : Array4 H V R) = 1 := by
  ext ⟨i,r⟩ ⟨j,s⟩
  simp [vertical, Matrix.one_apply, eq_comm (a := s) (b := r)]

variable [Fintype H] [Fintype V]

def next (A : Array4 H V R) : Array4 H V R := vertical A.adjugate

def steps (A : Array4 H V R) : ℕ → Array4 H V R
  | 0 => A
  | n+1 => next (steps A n)

/-- An arbitrary homomorphism to a nonzero commutative ring suffices. -/
theorem reductions (f : R →+* S) {A : Array4 H V R}
    (h : f.mapMatrix A = 1) (n : ℕ) : f.mapMatrix (steps A n) = 1 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [steps, next, vertical_map, f.map_adjugate, ih, adjugate_one, vertical_one]

theorem nonsingular [Nontrivial S] (f : R →+* S) {A : Array4 H V R}
    (h : f.mapMatrix A = 1) (n : ℕ) : (steps A n).det ≠ 0 := by
  intro he
  have hn := f.map_det (steps A n)
  rw [reductions f h n, det_one, he, map_zero] at hn
  exact zero_ne_one hn

theorem contract (A : Array4 H V R) (i j : H) (r s : V) :
    (∑ k : H, ∑ t : V, A (i,r) (k,t) * next A (k,s) (j,t)) =
      A.det * (if i = j then (1 : R) else 0) * (if r = s then 1 else 0) := by
  have he := congrFun (congrFun (Matrix.mul_adjugate A) (i,r)) (j,s)
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul] at he
  change (∑ k : H, ∑ t : V, A (i,r) (k,t) * A.adjugate (k,t) (j,s)) = _
  rw [he]
  by_cases hij : i = j <;> by_cases hrs : r = s <;>
    simp [Matrix.one_apply, hij, hrs]

end V88.Dual
