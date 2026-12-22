import Mathlib.Analysis.Subadditive
import Mathlib.Tactic.Linarith

/-! A logarithmic upper bound on a commutative monoid with a
distributive binary operation and a compatible supply relation.
Zero tensors are omitted. No cancellation or total order is assumed. -/

namespace V88.Lower
open Set Filter Topology
noncomputable section

structure Rule (M : Type*) [CommMonoid M] where
  rel : M → M → Prop
  refl : ∀ x, rel x x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z
  one : ∀ x, rel 1 x
  mul : ∀ {x y a b}, rel x a → rel y b → rel (x*y) (a*b)
  join : M → M → M
  merge : ∀ {x y a b}, rel x a → rel y b → rel (join x y) (join a b)
  dist : ∀ x y z, join x y * z = join (x*z) (y*z)

variable {M : Type*} [CommMonoid M]

structure Bound (R : Rule M) (C : ℝ) (H : M → ℝ) : Prop where
  nn : ∀ x, 0 ≤ H x
  unit : H 1 = 0
  sub : ∀ x y, H (x*y) ≤ H x + H y
  fork : ∀ x y, H (R.join x y) ≤ max (H x) (H y) + C

structure Weak (R : Rule M) (C : ℝ) (f : M → ℝ) : Prop extends Bound R C f where
  mono : ∀ {x y}, R.rel x y → f x ≤ f y

structure Rooted (R : Rule M) (C : ℝ) (f : M → ℝ) : Prop extends Weak R C f where
  power : ∀ (x : M) (n : ℕ), f (x^n) = n * f x

variable {R : Rule M} {C : ℝ} {H f : M → ℝ}

theorem Rule.powers {x y : M} (h : R.rel x y) (n : ℕ) : R.rel (x^n) (y^n) := by
  induction n with
  | zero => simpa only [pow_zero] using R.refl (1 : M)
  | succ n ih => rw [pow_succ, pow_succ]; exact R.mul ih h

def cost (R : Rule M) (H : M → ℝ) (x : M) := sInf (H '' {y | R.rel x y})

theorem supplies (R : Rule M) (H : M → ℝ) (x : M) :
    (H '' {y | R.rel x y}).Nonempty := ⟨_, x, R.refl _, rfl⟩

theorem Bound.le (h : Bound R C H) {x y : M} (r : R.rel x y) : cost R H x ≤ H y := by
  refine csInf_le ⟨0, ?_⟩ ⟨y,r,rfl⟩
  rintro _ ⟨a,_,rfl⟩
  exact h.nn _

theorem near (R : Rule M) (H : M → ℝ) (x : M) {ε : ℝ} (he : 0 < ε) :
    ∃ a, R.rel x a ∧ H a < cost R H x + ε := by
  obtain ⟨_, ⟨a,ha,rfl⟩, h⟩ := exists_lt_of_csInf_lt (supplies R H x)
    (lt_add_of_pos_right (cost R H x) he)
  exact ⟨a,ha,h⟩

theorem Bound.weak (h : Bound R C H) : Weak R C (cost R H) := by
  have hn (x : M) : 0 ≤ cost R H x := by
    refine le_csInf (supplies R H x) ?_
    rintro _ ⟨a,_,rfl⟩
    exact h.nn _
  refine ⟨⟨hn, ((h.le (R.refl 1)).trans_eq h.unit).antisymm (hn _), ?_, ?_⟩, ?_⟩
  · intro x y
    refine le_of_forall_pos_le_add fun ε he => ?_
    obtain ⟨a, ha, ea⟩ := near R H x (half_pos he)
    obtain ⟨b, hb, eb⟩ := near R H y (half_pos he)
    exact ((h.le (R.mul ha hb)).trans (h.sub a b)).trans (by linarith)
  · intro x y
    refine le_of_forall_pos_le_add fun ε he => ?_
    obtain ⟨a, ha, ea⟩ := near R H x he
    obtain ⟨b, hb, eb⟩ := near R H y he
    refine ((h.le (R.merge ha hb)).trans (h.fork a b)).trans ?_
    rw [add_right_comm _ C ε, ← max_add_add_right (cost R H x) (cost R H y) ε]
    exact add_le_add_left (max_le_max ea.le eb.le) _
  · intro x y r
    refine le_csInf (supplies R H y) ?_
    rintro _ ⟨a,ha,rfl⟩
    exact h.le (R.trans r ha)

end
end V88.Lower
