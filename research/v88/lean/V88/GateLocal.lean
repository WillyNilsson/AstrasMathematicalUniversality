import V88.GateRatio

/-! Primitive local inputs, up to permutation, inclusion and projection.
Products are written multiplicatively. The reference record can
depend on the same input format as the signal record. -/
namespace V88.Gate
open Filter Topology

variable {M : Type*} [CommMonoid M] (P : M → ℝ) (G D : M → ℕ → M)

structure Data : Prop where
  power : ∀ (x : M) (r : ℕ), P (x^r) = r*P x
  lower : ∀ x z, P z ≤ P (x*z)
  upper : ∀ x z, P (x*z) ≤ P x+P z
  signal : ∀ x z, Tendsto (fun t => P (G x t*z)) atTop (𝓝 (P (x*z)))
  reference : ∀ x z, Tendsto (fun t => P (D x t*z)) atTop (𝓝 (P z))

def passes (a : ℝ) (x z : M) (t r m i : ℕ) : Prop :=
  m*a+P ((D x t)^r*z^i) ≤ P ((G x t)^r*z^i)

def stable (a : ℝ) (z : M) : Prop :=
  ∀ (x : M) (t r m i : ℕ), 0 < r →
    passes P G D a x z t r m i → passes P G D a x z t r m (i+1)

theorem loss {a : ℝ} (pos : 0 < a) (h : Data P G D) {x z : M}
    (gap : P (x*z) < P x + P z) :
    ∃ r m : ℕ, 0 < r ∧ ∀ᶠ t in atTop, ∃ i < r,
      passes P G D a x z t r m i ∧ ¬ passes P G D a x z t r m (i+1) := by
  have p1 : P 1 = 0 := by simpa using h.power 1 0
  have init : Tendsto (fun t => P (G x t)-P (D x t)) atTop (𝓝 (P x)) := by
    simpa [p1] using (h.signal x 1).sub (h.reference x 1)
  have last := (h.signal x z).sub (h.reference x z)
  obtain ⟨r,m,hr,flip'⟩ := flip pos (sub_nonneg.mpr (h.lower x z))
    (by linarith : P (x*z)-P z < P x) init last
  refine ⟨r,m,hr,?_⟩
  filter_upwards [flip'] with t ht
  apply first_loss (passes P G D a x z t r m)
  · have l := ht.1
    simp only [yes,mul_sub] at l
    simp only [passes,pow_zero,mul_one,h.power]
    linarith
  · have u := ht.2
    simp only [yes,mul_sub,not_le] at u
    simp only [passes,← mul_pow,h.power]
    linarith

theorem iff_add {a : ℝ} (pos : 0 < a) (h : Data P G D) (z : M) :
    stable P G D a z ↔ ∀ x, P (x*z) = P x+P z := by
  constructor
  · intro hs x
    refine le_antisymm (h.upper _ _) (le_of_not_gt (fun gap => ?_))
    obtain ⟨r,m,hr,ev⟩ := loss P G D pos h gap
    obtain ⟨t,i,_,ha,hb⟩ := ev.exists
    exact hb (hs x t r m i hr ha)
  · intro shift x t r m i _ ha
    unfold passes at ha ⊢
    rw [pow_succ,← mul_assoc,← mul_assoc,shift,shift]
    linarith

end V88.Gate
