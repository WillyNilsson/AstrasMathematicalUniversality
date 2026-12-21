import V87.Angle

/-!
Independent repetition adds conditional entropies, variances of the conditional
surprisals, and squared distances of information points.
-/

open Function Discrete Finset Real
open scoped BigOperators

namespace V87.Measurements

variable {α β γ η Ω Λ : Type} [Fintype Ω] [Nonempty Ω] [Fintype Λ] [Nonempty Λ]

omit [Nonempty Ω] [Nonempty Λ] in
private theorem surprise_prod (f : Ω → α) (g : Ω → β) (p : Λ → γ) (q : Λ → η) (x : Ω × Λ) :
    univ.condSurprisal (Prod.map f p) (Prod.map g q) x =
      univ.condSurprisal f g x.1 + univ.condSurprisal p q x.2 := by
  have row : univ.fibre (Prod.map g q) x = univ.fibre g x.1 ×ˢ univ.fibre q x.2 := by
    ext z; simp [Prod.map]
  unfold condSurprisal surprisal
  rw [row]
  simp only [Prod.map, Prod.mk.injEq]
  rw [prob_product _ _ (f · = f x.1) (p · = p x.2)]
  rw [log_mul (prob_pos (s := univ.fibre g x.1) (E := (f · = f x.1)) (ω := x.1) (by simp) (by rfl)).ne'
    (prob_pos (s := univ.fibre q x.2) (E := (p · = p x.2)) (ω := x.2) (by simp) (by rfl)).ne', neg_add]

private theorem mean_prod (f : Ω → ℝ) (g : Λ → ℝ) :
    (𝔼 x : Ω × Λ, (f x.1 + g x.2)) = (𝔼 x, f x) + (𝔼 y, g y) := by
  simp [← univ_product_univ, expect_product, expect_add_distrib]

private theorem cost_prod (f : Ω → α) (g : Ω → β) (p : Λ → γ) (q : Λ → η) :
    univ.condEntropy (Prod.map f p) (Prod.map g q) =
      univ.condEntropy f g + univ.condEntropy p q := by
  unfold condEntropy
  simp only [surprise_prod]
  exact mean_prod (univ.condSurprisal f g) (univ.condSurprisal p q)

private theorem variance_prod (f : Ω → α) (g : Ω → β) (p : Λ → γ) (q : Λ → η) :
    variance (Prod.map f p) (Prod.map g q) = variance f g + variance p q := by
  let a := fun x => univ.condSurprisal f g x - univ.condEntropy f g
  let b := fun y => univ.condSurprisal p q y - univ.condEntropy p q
  have zero : 𝔼 y, b y = 0 := by
    simp [b, expect_sub_distrib, condEntropy]
  have add (x : Ω × Λ) : univ.condSurprisal (Prod.map f p) (Prod.map g q) x -
      univ.condEntropy (Prod.map f p) (Prod.map g q) = a x.1 + b x.2 := by
    rw [surprise_prod, cost_prod]; unfold a b; ring
  have cross : (𝔼 z : Ω × Λ, 2 * a z.1 * b z.2) = 0 := by
    rw [← univ_product_univ, expect_product]
    simp [← mul_expect, zero]
  unfold variance
  simp only [add, add_sq, expect_add_distrib, cross, add_zero]
  simpa only [expect_add_distrib] using mean_prod (fun x => a x ^ 2) (fun y => b y ^ 2)

variable (R : Measurements)

/-- Bundle 2^k copies without choosing coordinates for the product alphabets. -/
theorem copies (ok : R.On Ω) [Fintype α] [Fintype β] (f : Ω → α) (g : Ω → β) (k : ℕ) :
    ∃ (S A B : Type) (_ : Fintype S) (_ : Nonempty S) (_ : Fintype A) (_ : Fintype B)
      (p : S → A) (q : S → B),
      R.On S ∧ univ.condEntropy p q = 2 ^ k * univ.condEntropy f g ∧
      univ.condEntropy q p = 2 ^ k * univ.condEntropy g f ∧
      variance p q = 2 ^ k * variance f g ∧ variance q p = 2 ^ k * variance g f ∧
      R.D p q = 2 ^ k * R.D f g := by
  induction k with
  | zero =>
    exact ⟨Ω, α, β, inferInstance, inferInstance, inferInstance, inferInstance, f, g, ok, by simp⟩
  | succ k ih =>
    obtain ⟨S, A, B, fs, ns, fa, fb, p, q, valid, pq, qp, vp, vq, d⟩ := ih
    exact ⟨S × S, A × A, B × B, inferInstance, inferInstance, inferInstance, inferInstance,
      Prod.map p p, Prod.map q q, R.prod valid valid, by
        simp only [cost_prod, variance_prod, R.double valid, pq, qp, vp, vq, d, pow_succ]
        exact ⟨by ring, by ring, by ring, by ring, by ring⟩⟩

end V87.Measurements
