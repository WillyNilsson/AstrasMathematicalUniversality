import V88.LowerSelect

/-! A single additive lower choice with a prescribed anchor and a lower
threshold on one other tensor, which itself can be a whole product. -/
namespace V88.Lower
open Set Filter Topology
noncomputable section

variable {M : Type*} [CommMonoid M] {R : Rule M} {C : ℝ} {H p : M → ℝ}

/-- Pin two arbitrary factors by pinning their product. -/
theorem pair (h : Rooted R C p) {v x : M} (e : p (x*v) = p x+p v) :
    ∃ g, Rooted R C g ∧ g ≤ p ∧ g v = p v ∧ g x = p x ∧
      ∀ a b, g (a*b) = g a + g b := by
  obtain ⟨g,hg,l,pin,add⟩ := select h (x*v)
  rw [add,e] at pin
  exact ⟨g,hg,l,by linarith [l x,l v], by linarith [l x,l v],add⟩

theorem rate_test (h : Bound R C H) {x : M} {t : ℝ}
    (test : ∀ (n : ℕ) (y : M), R.rel (x^n) y → n*t ≤ H y) :
    t ≤ h.weak.rate x := by
  apply ge_of_tendsto (h.weak.limit x)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ)), mul_comm]
  refine le_csInf (supplies R H _) ?_
  rintro _ ⟨a,ha,rfl⟩
  exact test n a ha

theorem sharp (h : Rooted R C p) (le : p ≤ H)
    {v x : M} {b : ℝ} (t : ∀ k : ℕ, k*H v + b ≤ p (v^k*x)) :
    p v = H v := by
  by_contra! hne
  have pos := sub_pos.mpr (lt_of_le_of_ne (le v) hne)
  obtain ⟨k,hk⟩ := exists_nat_gt ((p x-b)/(H v-p v))
  have hi := (div_lt_iff₀ pos).mp hk
  have lo := (t k).trans (h.sub _ _)
  rw [h.power] at lo
  linarith

/-- A sharp lower price for the anchor and a test at a second
factor require only the prescribed comparisons of their products. -/
theorem marked (h : Bound R C H) (v x : M) (b : ℝ) :
    (∀ (k n : ℕ) (y : M), R.rel ((v^k*x)^n) y → n*(k*H v+b) ≤ H y) ↔
      ∃ g, Rooted R C g ∧ g ≤ H ∧ g v = H v ∧ b ≤ g x ∧
        ∀ a z, g (a*z) = g a + g z := by
  constructor
  · intro test
    let p := h.weak.rate
    have q : Rooted R C p := h.weak.rooted
    have le : p ≤ H := fun t => (h.weak.rate_le t).trans (h.le (R.refl t))
    have low (k : ℕ) : k*H v + b ≤ p (v^k*x) := rate_test h (test k)
    have pin := sharp q le low
    have good : b ≤ shift p v x := by
      refine ge_of_tendsto (q.conv v x) (Eventually.of_forall fun k => ?_)
      unfold diff
      rw [pin]
      linarith [low k]
    have eq : shift p v (x*v) = shift p v x + shift p v v := by
      rw [q.keep,q.plus]
    obtain ⟨g,hg,sub,atv,atx,add⟩ := pair (q.shifted v) eq
    exact ⟨g,hg,sub.trans ((q.below v).trans le),atv.trans ((q.keep v).trans pin),
      good.trans_eq atx.symm,add⟩
  · rintro ⟨g,hg,l,e,t,add⟩ k n y r
    have a := (hg.mono r).trans (l y)
    rw [hg.power,add,hg.power,e] at a
    exact (mul_le_mul_of_nonneg_left (add_le_add_right t _) (Nat.cast_nonneg n)).trans a

end
end V88.Lower
