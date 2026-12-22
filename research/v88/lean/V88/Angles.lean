import V88.TiltedLimit

/-! Conditional preflat bound at arbitrary sites, with the binary
orthogonal specialization. Geometry enters through five simultaneous
finite tests on each oriented ray. Natural logarithms throughout. -/

open Real Filter Topology
open scoped RealInnerProductSpace
noncomputable section

namespace V88.Fusion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At each direction the family of prices is allowed to be different.
a and a' are the horizontal sites. The points b and b' the original vertical sites. -/
def rayTests (P L d : ℝ) (r : ℕ → ℝ) (a a' b b' : E) : Prop :=
  ∀ v : E, ‖v‖ = 1 → ∃ F : ℕ → ℝ → ℝ,
  (∀ R, F 0 R = ‖L • (a - a')‖) ∧ (∀ m, Antitone (centered r F m)) ∧
  (∀ m, ∀ᶠ R in atTop, -L*transit v a a' R ≤ centered r F m R) ∧
  (∀ᶠ R in atTop, centered r F 1 R ≤ P + log d*transit v b' b R) ∧
  (∀ m, ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ R in atTop, words (2*R) (F m R) (F (m+2) R) (F (m+1) R + 2*R*log d + ε R))

theorem oblique {P L d : ℝ} (hd : 2 ≤ d) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (h0 : r 0 = 1) (h1 : r 1 = d) (dim : ∀ i, r i + r (i+2) = d * r (i+1))
    (e : E) (he : ‖e‖ = 1) (a a' b b' : E) (test : rayTests P L d r a a' b b') :
    share d * ‖L • (a-a')‖ + ‖(1-share d) • (L • (a-a')) + log d • (b'-b)‖ ≤ P := by
  apply optimize e he
  intro v hv
  obtain ⟨F,base,move,cut,back,blocks⟩ := test v hv
  have hl := (transit_limit hv a a').const_mul (-L)
  have hu := ((transit_limit hv b' b).const_mul (log d)).const_add P
  rw [neg_mul_neg] at hl
  rw [mul_neg, ← sub_eq_add_neg] at hu
  rw [real_inner_smul_right, real_inner_smul_right]
  exact limiting hd r hr h0 h1 dim F base move hl hu cut back blocks

theorem share_two : share 2 = 1/2 := by
  norm_num [share, root]

theorem binary_square {X Y : E} (h : ⟪X,Y⟫ = 0) (L : ℝ) (hL : 0 ≤ L)
    (hx : ‖X‖ = 2*L) (hy : ‖Y‖ = 2*L) :
    share 2 * ‖X‖ + ‖(1-share 2) • X + Y‖ = (1+√5)*L := by
  rw [share_two, hx]
  have hs : ‖(1-(1:ℝ)/2) • X + Y‖ = √5 * L := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_add_sq_real, norm_smul_of_nonneg (by norm_num), hx, hy,
      real_inner_smul_left, h, mul_pow (√5), Real.sq_sqrt (by norm_num)]
    ring
  rw [hs]
  ring

end V88.Fusion
