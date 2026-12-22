import V88.LowerJoin

/-! Subtract the cost of a long auxiliary product. This makes one
chosen factor additive and leaves already additive factors unchanged. -/
namespace V88.Lower
open Set Filter Topology
noncomputable section

variable {M : Type*} [CommMonoid M] {R : Rule M} {C : ℝ} {p : M → ℝ}

def diff (p : M → ℝ) (v x : M) (n : ℕ) := p (v^n*x) - n*p v
def shift (p : M → ℝ) (v x : M) := ⨅ n, diff p v x n

namespace Rooted
variable (h : Rooted R C p)

include h
theorem dec (v x : M) : Antitone (diff p v x) := by
  apply antitone_nat_of_succ_le
  intro n
  unfold diff
  rw [pow_succ', mul_assoc, Nat.cast_succ]
  linarith [h.sub v (v^n*x)]

theorem pos (v x : M) (n : ℕ) : 0 ≤ diff p v x n := by
  have b := h.mono (R.mul (R.refl (v^n)) (R.one x))
  rw [mul_one,h.power] at b
  exact sub_nonneg.mpr b

theorem conv (v x : M) : Tendsto (diff p v x) atTop (𝓝 (shift p v x)) := by
  refine tendsto_atTop_ciInf (h.dec v x) ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact h.pos v x n

theorem below (v : M) : shift p v ≤ p := by
  intro x
  apply le_of_tendsto (h.conv v x)
  refine Eventually.of_forall fun n => (h.dec v x (Nat.zero_le n)).trans_eq ?_
  simp [diff]

theorem shift_mono (v : M) {x y : M} (hxy : R.rel x y) : shift p v x ≤ shift p v y :=
  le_of_tendsto_of_tendsto' (h.conv _ _) (h.conv _ _) fun n =>
    sub_le_sub_right (h.mono (R.mul (R.refl (v^n)) hxy)) _

theorem shift_sub (v x y : M) : shift p v (x*y) ≤ shift p v x + shift p v y := by
  refine le_of_tendsto_of_tendsto' ((h.conv v _).comp (times two_ne_zero))
    ((h.conv v _).add (h.conv v _)) fun n => ?_
  change diff p v (x*y) (2*n) ≤ _
  unfold diff
  rw [two_mul, pow_add, mul_mul_mul_comm, Nat.cast_add]
  linarith [h.sub (v^n*x) (v^n*y)]

theorem shift_fork (v x y : M) :
    shift p v (R.join x y) ≤ max (shift p v x) (shift p v y) + C := by
  refine le_of_tendsto_of_tendsto' (h.conv _ _)
    (((h.conv _ _).max (h.conv _ _)).add_const _) fun n => ?_
  unfold diff
  rw [mul_comm _ (R.join _ _), R.dist, mul_comm x, mul_comm y,
      sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, max_add_add_right,
      add_right_comm _ _ C]
  exact add_le_add_left (h.fork _ _) _

theorem shift_power (v x : M) (k : ℕ) :
    shift p v (x^k) = k * shift p v x := by
  by_cases hk : k = 0
  · have hn := ge_of_tendsto (h.conv v 1) (Eventually.of_forall (h.pos v 1))
    simpa only [hk, pow_zero, Nat.cast_zero, zero_mul] using
      ((h.below v 1).trans_eq h.unit).antisymm hn
  refine tendsto_nhds_unique ((h.conv v (x^k)).comp (times hk))
    (((h.conv v x).const_mul (k : ℝ)).congr (fun n => ?_))
  change (k : ℝ) * diff p v x n = diff p v (x^k) (k*n)
  unfold diff
  rw [Nat.mul_comm k n, pow_mul, ← mul_pow, h.power, Nat.cast_mul]
  ring

theorem shifted (v : M) : Rooted R C (shift p v) := by
  have nn (x : M) := ge_of_tendsto (h.conv v x) (Eventually.of_forall (h.pos v x))
  exact ⟨⟨⟨nn,((h.below v 1).trans_eq h.unit).antisymm (nn _),
    h.shift_sub v, h.shift_fork v⟩, h.shift_mono v⟩, h.shift_power v⟩

theorem keep (v : M) : shift p v v = p v := by
  refine tendsto_nhds_unique (h.conv v v) (tendsto_const_nhds.congr (fun n => ?_))
  change p v = p (v^n*v) - n*p v
  rw [← pow_succ, h.power, Nat.cast_succ]
  ring

theorem plus (v x : M) : shift p v (x*v) = shift p v x + p v := by
  refine tendsto_nhds_unique (h.conv v (x*v))
    ((((h.conv v x).comp (tendsto_atTop_mono (fun n : ℕ => Nat.le_succ n) tendsto_id)).add_const
      (p v)).congr (fun n => ?_))
  change diff p v x (n+1) + p v = diff p v (x*v) n
  unfold diff
  rw [pow_succ, mul_assoc, mul_comm v x, Nat.cast_succ]
  ring

theorem retain {D : M} (a : ∀ x, p (x*D) = p x + p D) (v : M) :
    shift p v D = p D := by
  refine tendsto_nhds_unique (h.conv v D) (tendsto_const_nhds.congr (fun n => ?_))
  change p D = p (v^n*D) - n*p v
  rw [a, h.power]
  ring

end Rooted
end
end V88.Lower
