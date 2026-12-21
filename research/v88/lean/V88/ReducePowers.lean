import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

/-! Division-free interpolation on a finite alphabet. Multiply by W-c
to remove one value, then induct on the number of possible letters.
No field assumption or interpolation denominators. -/

namespace V88.Readings

open Finset Submodule
open scoped Classical

variable {A R X : Type} [CommRing R] (W : A → R) (x : X → A)
  (Q : Submodule R (X → R))

theorem reduce (s : Finset A) (f : X → R) (support : ∀ a, x a ∉ s → f a = 0)
    (small : ∀ i : ℕ, i < s.card → (fun a => f a * W (x a)^i) ∈ Q) (j : ℕ) :
    (fun a => f a * W (x a)^j) ∈ Q := by
  induction s using Finset.induction_on generalizing f j with
  | empty =>
    have hz : f = 0 := funext fun a => support a (notMem_empty _)
    subst f
    simp
    exact Q.zero_mem
  | @insert b s hb ih =>
    rw [card_insert_of_notMem hb] at small
    let g : X → R := fun a => f a * (W (x a)-W b)
    have gs (a : X) (h : x a ∉ s) : g a = 0 := by
      by_cases he : x a = b
      · simp [g,he]
      have hv := support a (by simp [he,h])
      simp [g,hv]
    have eq (n : ℕ) :
        (fun a => g a * W (x a)^n) =
        (fun a => f a * W (x a)^(n+1)) - W b • (fun a => f a * W (x a)^n) := by
      funext a
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, g, pow_succ]
      ring
    have low (i : ℕ) (hi : i < s.card) : (fun a => g a * W (x a)^i) ∈ Q := by
      rw [eq]
      exact Q.sub_mem (small _ (Nat.succ_lt_succ hi)) (Q.smul_mem (W b) (small _ (by omega)))
    induction j with
    | zero => exact small _ (Nat.zero_lt_succ _)
    | succ j ihj =>
      have h := ih g gs low j
      rw [eq] at h
      simpa only [sub_add_cancel] using Q.add_mem h (Q.smul_mem (W b) ihj)

theorem reduce_all [Fintype A] (f : X → R)
    (small : ∀ i : ℕ, i < Fintype.card A → (fun a => f a * W (x a)^i) ∈ Q)
    (j : ℕ) : (fun a => f a * W (x a)^j) ∈ Q :=
  reduce W x Q univ f (by simp) (by rwa [card_univ]) j

variable [Fintype A]

def monoPair (ij : Fin (Fintype.card A) × Fin (Fintype.card A)) (x : A × A) : R :=
  W x.1 ^ ij.1.val * W x.2 ^ ij.2.val

def pairs : Submodule R (A × A → R) := span R (Set.range (monoPair W))

theorem in_pairs (i j : ℕ) : (fun a : A × A => W a.1^i * W a.2^j) ∈ pairs W := by
  apply reduce_all W Prod.snd (pairs W) (fun a => W a.1^i) _ j
  intro b hb
  have he := reduce_all W Prod.fst (pairs W) (fun a => W a.2^b) (j := i)
  simp_rw [mul_comm (W _ ^ b)] at he
  apply he
  intro c hc
  exact subset_span ⟨(⟨c,hc⟩,⟨b,hb⟩),rfl⟩

end V88.Readings
