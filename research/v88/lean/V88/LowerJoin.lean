import V88.LowerRate

/-! A uniform logarithmic cost for branching survives regularization.
Distribute one join at a time and use an affine estimate for each power. -/
namespace V88.Lower
open Set Filter Topology
noncomputable section

variable {M : Type*} [CommMonoid M] {R : Rule M} {C : ℝ} {f : M → ℝ}

namespace Weak
variable (h : Weak R C f)

include h in
theorem words (x y : M) {r A B : ℝ}
    (hx : ∀ a : ℕ, f (x^a) ≤ a*r+A) (hy : ∀ b : ℕ, f (y^b) ≤ b*r+B)
    (n a b : ℕ) :
    f (R.join x y ^ n * (x^a * y^b)) ≤ (n+a+b : ℝ)*r + n*C + (A+B) := by
  induction n generalizing a b with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, zero_mul, add_zero]
    linarith [h.sub (x^a) (y^b), hx a, hy b]
  | succ n ih =>
    rw [pow_succ', mul_assoc, R.dist, Nat.cast_succ]
    refine (h.fork _ _).trans (le_sub_iff_add_le.mp (max_le ?_ ?_))
    · rw [show x * (R.join x y ^ n * (x^a * y^b)) =
          R.join x y ^ n * (x^(a+1)*y^b) by rw [pow_succ]; ac_rfl]
      have h1 := ih (a+1) b
      rw [Nat.cast_add, Nat.cast_one] at h1
      linarith
    · rw [show y * (R.join x y ^ n * (x^a * y^b)) =
          R.join x y ^ n * (x^a*y^(b+1)) by rw [pow_succ]; ac_rfl]
      have h1 := ih a (b+1)
      rw [Nat.cast_add, Nat.cast_one] at h1
      linarith

theorem rate_fork (x y : M) : h.rate (R.join x y) ≤ max (h.rate x) (h.rate y) + C := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  let r := max (h.rate x) (h.rate y) + ε
  obtain ⟨A,ha⟩ := h.upper x (show h.rate x < r from
    (le_max_left _ _).trans_lt (lt_add_of_pos_right _ he))
  obtain ⟨B,hb⟩ := h.upper y (show h.rate y < r from
    (le_max_right _ _).trans_lt (lt_add_of_pos_right _ he))
  rw [add_right_comm _ C ε, ← add_zero (r+C)]
  apply le_of_tendsto_of_tendsto (h.limit _)
    (tendsto_const_nhds.add (tendsto_natCast_atTop_atTop.const_div_atTop (A+B)))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hh := h.words x y ha hb n 0 0
  simp only [Nat.cast_zero, pow_zero, mul_one, add_zero] at hh
  rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
  linarith

theorem rooted : Rooted R C h.rate :=
  ⟨⟨⟨h.rate_nn, h.rate_unit, h.rate_sub, h.rate_fork⟩, h.rate_mono⟩,h.rate_power⟩

end Weak

/-- At every tensor, a single rooted bound attains the infimum of all supply
costs per copy, simultaneously. Additive selection will require an anchor. -/
theorem start {H : M → ℝ} (h : Bound R C H) (D : M)
    (pin : ∀ (n : ℕ) (y : M), R.rel (D^n) y → n * H D ≤ H y) :
    ∃ p, Rooted R C p ∧ p ≤ H ∧ p D = H D := by
  have le : h.weak.rate ≤ H := fun x => (h.weak.rate_le x).trans (h.le (R.refl x))
  refine ⟨_,h.weak.rooted,le,(le D).antisymm ?_⟩
  apply ge_of_tendsto (h.weak.limit D)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ)), mul_comm]
  refine le_csInf (supplies R H _) ?_
  rintro _ ⟨a,ha,rfl⟩
  exact pin n a ha

end
end V88.Lower
