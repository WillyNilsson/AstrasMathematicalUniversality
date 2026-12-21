import V88.Degrees
import Mathlib.Algebra.Polynomial.Inductions

/-! The exact sequence for appending one binary letter after the alternating
change of basis. Degree ≤ m polynomials index the classes with 0,...,m ones. -/

noncomputable section

open Polynomial

namespace V88.Fusion

def liftPair (g : Form) : Pair :=
  fun i => if i then divX g else C (g.coeff 0)

theorem lift_small {m : ℕ} {g : Form} (hg : small (m+1) g) (i : Bool) :
    small m (liftPair g i) := by
  intro n hn
  cases i with
  | false =>
    simp [liftPair, coeff_C, (Nat.zero_lt_of_lt hn).ne']
  | true =>
    simp only [liftPair, ite_true, coeff_divX]
    exact hg (n+1) (Nat.succ_lt_succ hn)

theorem join_lift (g : Form) : join (liftPair g) = g := by
  simp [join, liftPair, add_comm]

theorem skew_injective : Function.Injective skew := by
  intro g h he
  exact congrFun he true

theorem kernel {m : ℕ} {f : Pair} (hf : ∀ i, small (m+1) (f i)) :
    join f = 0 ↔ ∃ g, small m g ∧ f = skew g := by
  constructor
  · intro h
    have he : f false = -(X * f true) := eq_neg_of_add_eq_zero_left h
    refine ⟨f true,?_,?_⟩
    · intro n hn
      have hh := hf false (n+1) (Nat.succ_lt_succ hn)
      rw [he, coeff_neg, coeff_X_mul, neg_eq_zero] at hh
      exact hh
    · funext i
      cases i with
      | false => exact he
      | true => rfl
  · rintro ⟨g,-,rfl⟩
    exact join_skew g

theorem exact_at (m : ℕ) :
    Function.Injective skew ∧
    (∀ f, (∀ i, small (m+1) (f i)) → (join f = 0 ↔ ∃ g, small m g ∧ f = skew g)) ∧
    (∀ g, small (m+2) g → ∃ f, (∀ i, small (m+1) (f i)) ∧ join f = g) := by
  exact ⟨skew_injective, fun _ hf => kernel hf, fun g hg => ⟨liftPair g,lift_small hg,join_lift g⟩⟩

end V88.Fusion
