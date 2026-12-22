import V88.FirstSplit

/-! Two strict scalar inequalities force simultaneous exponential
decay of the low-error mass and the retained price mass. -/
namespace V88.ReverseCut
open Finset Filter Real Topology
noncomputable section

def survives (u p : Fin 3 → ℝ) : Prop :=
  ∀ a b r : ℝ, 0 < b → 0 ≤ r → r < 1 → ∃ n : ℕ,
    r^n < (∑ w ∈ few (Fin n) a b, mass u w) ∨
    r^n < (∑ w ∈ many (Fin n) a b, mass p w)

variable {u p : Fin 3 → ℝ} {a x z : ℝ}

theorem tilt_low (f : Fin 3 → ℝ) (h : exp x * f 0 + f 1 < exp (a*x)) :
    ∃ y : ℝ, y ≤ 0 ∧ ∀ᶠ b : ℝ in 𝓝 0, factor f a b x y < 1 := by
  have t : Tendsto (pressure f x) atBot (𝓝 (exp x * f 0 + f 1)) := by
    unfold pressure
    simpa only [zero_mul,add_zero] using
      (tendsto_exp_atBot.mul_const (f 2)).const_add (exp x * f 0 + f 1)
  obtain ⟨y,hy,hy'⟩ := ((eventually_le_atBot 0).and (t.eventually_lt_const h)).exists
  have c : Continuous (fun b => exp (-(a*x+b*y))*pressure f x y) :=
    (Real.continuous_exp.comp (continuous_const.add
      (continuous_id'.mul continuous_const)).neg).mul continuous_const
  refine ⟨y,hy,c.continuousAt.eventually_lt_const ?_⟩
  simp only [zero_mul,add_zero,exp_neg]
  rwa [inv_mul_lt_iff₀ (exp_pos _),mul_one]

theorem dual (hu : ∀ i, 0 ≤ u i) (hp : ∀ i, 0 ≤ p i) (hs : survives u p)
    (hx : x ≤ 0) (h : exp x*u 0+u 1 < exp (a*x)) (hz : 0 ≤ z) :
    exp (a*z) ≤ exp z*p 0+p 1 := by
  by_contra! hbad
  obtain ⟨y,hy,t⟩ := tilt_low u h
  obtain ⟨w,hw,s⟩ := tilt_low p hbad
  have pos : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  obtain ⟨b,hb,h₁,h₂⟩ := (pos.and ((t.and s).filter_mono nhdsWithin_le_nhds)).exists
  let r := max (factor u a b x y) (factor p a b z w)
  have nn (f : Fin 3 → ℝ) (hf : ∀ i, 0 ≤ f i) (v t : ℝ) : 0 ≤ factor f a b v t :=
    mul_nonneg (exp_pos _).le (pressure_nn f hf v t)
  obtain ⟨n,hn⟩ := hs a b r hb ((nn u hu x y).trans (le_max_left _ _)) (max_lt h₁ h₂)
  rcases hn with h1|h2
  · have l := upper_few (Fin n) u hu a b hx hy
    rw [Fintype.card_fin] at l
    exact h1.not_ge (l.trans (pow_le_pow_left₀ (nn _ hu _ _) (le_max_left _ _) _))
  · have l := upper_many (Fin n) p hp a b hz hw
    rw [Fintype.card_fin] at l
    exact h2.not_ge (l.trans (pow_le_pow_left₀ (nn _ hp _ _) (le_max_right _ _) _))

theorem square (hu : ∀ i, 0 ≤ u i) (hp : ∀ i, 0 ≤ p i) (hs : survives u p)
    (hx : x ≤ 0) (h : exp x*u 0+u 1 < exp (a*x)) (hl : p 1 ≤ 1) :
    a ≤ exp 1*p 0 := by
  have t := dual hu hp hs hx h zero_le_one
  rw [mul_one] at t
  linarith [Real.add_one_le_exp a]

end
end V88.ReverseCut
