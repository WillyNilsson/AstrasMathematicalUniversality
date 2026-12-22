import New.Lift.Height.Lipschitz

open Function Finset Real NumberField IsDedekindDomain Discrete CatZeroCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace

namespace V87

/-!
Two formulations of a height inequality. One is exact (+∞ allowed)
and the other uses finite Lipschitz bounds at all scales. The metric
estimate uses the ℓ² contraction of sorting, rather than a separate
triangle inequality for each output.
-/

/-- A family of Lipschitz envelopes. The last condition says that a
value can be approximated from above using finite upper bounds for the
unregularized height. It is automatic for infima over height witnesses. -/
structure Regularization (X : Type*) [MetricSpace X] where
  H : ℝ≥0 → X → ℝ
  lip : ∀ a x y, H a x ≤ H a y + a * dist x y
  approx : ∀ {a x z}, H a x < z →
    ∃ u c, (∀ b, H b u ≤ c) ∧ c + a * dist u x < z

namespace Regularization

variable {X : Type*} [MetricSpace X] (R : Regularization X)

/-- The epigraph of the supremum. Empty fibres represent infinite height. -/
def Cap (x : X) (c : ℝ) : Prop := ∀ a, R.H a x ≤ c

theorem closed : IsClosed {p : X × ℝ | R.Cap p.1 p.2} := by
  have eq : {p : X × ℝ | R.Cap p.1 p.2} =
      ⋂ a, {p : X × ℝ | R.H a p.1 ≤ p.2} := by ext; simp [Cap]
  rw [eq]
  refine isClosed_iInter fun a => ?_
  have h : LipschitzWith a (R.H a) := LipschitzWith.of_le_add_mul a (R.lip a)
  exact isClosed_le (h.continuous.comp continuous_fst) continuous_snd

/-- Recover the whole regularized family from the closed epigraph. -/
theorem recover (a : ℝ≥0) (x : X) (v : ℝ) :
    v ≤ R.H a x ↔ ∀ u c, R.Cap u c → v ≤ c + a * dist u x := by
  constructor
  · intro l u c cap
    have le := R.lip a x u
    rw [dist_comm] at le
    linarith [cap a]
  · intro all
    by_contra! h
    obtain ⟨u, c, known, lt⟩ := R.approx h
    exact (not_lt.mpr (all u c known)) lt

variable [Lattice X]

/-- Submodularity of the closed height minus the local reference T.
Only finite upper bounds enter. Thus a difference of infinities never occurs. -/
def Augmented (T : X → ℝ) : Prop :=
  ∀ x y c d, R.Cap x c → R.Cap y d →
    ∃ e f, R.Cap (x ⊓ y) e ∧ R.Cap (x ⊔ y) f ∧
      (e - T (x ⊓ y)) + (f - T (x ⊔ y)) ≤ (c - T x) + (d - T y)

/-- Keep the output scales independent. Any fixed finite rule for
the input scale gives the same implication in this direction. -/
theorem of_scale_rule {T : X → ℝ} (rate : ℝ≥0 → ℝ≥0 → ℝ≥0)
    (control : ∀ a b x y, R.H a (x ⊓ y) + R.H b (x ⊔ y) + submodularGap T x y ≤
      R.H (rate a b) x + R.H (rate a b) y) : R.Augmented T := by
  intro x y c d hx hy
  let k := c + d - submodularGap T x y
  have cmp (a b) : R.H a (x ⊓ y) ≤ k - R.H b (x ⊔ y) := by
    unfold k
    linarith only [control a b x y, hx (rate a b), hy (rate a b)]
  let vals := Set.range fun a => R.H a (x ⊓ y)
  have bd : BddAbove vals := ⟨_, Set.forall_mem_range.mpr (fun a => cmp a 0)⟩
  let e := sSup vals
  refine ⟨e, k - e, fun a => le_csSup bd ⟨a, rfl⟩, ?_, ?_⟩
  · intro b
    have le : e ≤ k - R.H b (x ⊔ y) :=
      csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr (fun a => cmp a b))
    linarith
  · unfold k submodularGap
    linarith

/-- The scale obtained by charging the two output distances jointly. -/
noncomputable def budget (G a b : ℝ≥0) : ℝ≥0 :=
  ⟨G + √(((a : ℝ) + G)^2 + ((b : ℝ) + G)^2), by positivity⟩

private theorem combine {r s u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (sort : r ^ 2 + s ^ 2 ≤ u ^ 2 + v ^ 2) (a b : ℝ) :
    a * r + b * s ≤ √(a ^ 2 + b ^ 2) * (u + v) := by
  have sum : r ^ 2 + s ^ 2 ≤ (u + v) ^ 2 := by nlinarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left sum (show 0 ≤ a ^ 2 + b ^ 2 by positivity),
    sq_nonneg (a * s - b * r)]

variable [IsSortingLattice X 2] {T : X → ℝ} {G : ℝ≥0}

/-- Reverse direction, now with the Euclidean budget. -/
theorem at_scale (ref : LipschitzWith G T) (rule : R.Augmented T) (a b : ℝ≥0) (x y : X) :
    R.H a (x ⊓ y) + R.H b (x ⊔ y) + submodularGap T x y ≤
      R.H (budget G a b) x + R.H (budget G a b) y := by
  rw [← sub_le_iff_le_add]
  apply (R.recover _ _ _).mpr
  intro u c hu
  rw [sub_le_comm]
  apply (R.recover _ _ _).mpr
  intro v d hv
  obtain ⟨e, f, he, hf, adj⟩ := rule u v c d hu hv
  have meet := R.lip a (x ⊓ y) (u ⊓ v)
  have join := R.lip b (x ⊔ y) (u ⊔ v)
  have cs := combine dist_nonneg dist_nonneg (IsSortingLattice.sort x u y v)
    ((a : ℝ) + G) ((b : ℝ) + G)
  have ml := ref.le_add_mul (u ⊓ v) (x ⊓ y)
  have jl := ref.le_add_mul (u ⊔ v) (x ⊔ y)
  rw [dist_comm] at ml jl
  rw [dist_comm u x, dist_comm v y]
  have co : ↑(budget G a b) = (G : ℝ) + √(((a : ℝ) + G)^2 + ((b : ℝ) + G)^2) := rfl
  unfold submodularGap
  rw [co]
  linarith only [cs, adj, he a, hf b, meet, join, ref.le_add_mul x u, ref.le_add_mul y v, ml, jl]

theorem budget_le (G a b : ℝ≥0) : budget G a b ≤ a + b + 3 * G := by
  change (G : ℝ) + √(((a : ℝ) + G)^2 + ((b : ℝ) + G)^2) ≤ ((a + b + 3 * G : ℝ≥0) : ℝ)
  push_cast
  have h : √(((a : ℝ) + G)^2 + ((b : ℝ) + G)^2) ≤ ((a : ℝ) + G) + ((b : ℝ) + G) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg (show 0 ≤ (a : ℝ) + G by positivity)
      (show 0 ≤ (b : ℝ) + G by positivity)]
  linarith

theorem budget_lt (G a b : ℝ≥0) (ha : 0 < (a : ℝ) + G) (hb : 0 < (b : ℝ) + G) :
    budget G a b < a + b + 3 * G := by
  change (G : ℝ) + √(((a : ℝ) + G)^2 + ((b : ℝ) + G)^2) < ((a + b + 3 * G : ℝ≥0) : ℝ)
  push_cast
  have h : √(((a : ℝ) + G)^2 + ((b : ℝ) + G)^2) < ((a : ℝ) + G) + ((b : ℝ) + G) := by
    apply (Real.sqrt_lt' (by linarith)).mpr
    nlinarith [mul_pos ha hb]
  linarith

theorem augmented_iff (ref : LipschitzWith G T) :
    R.Augmented T ↔ ∀ (a b : ℝ≥0) (x y : X),
      R.H a (x ⊓ y) + R.H b (x ⊔ y) + submodularGap T x y ≤
        R.H (budget G a b) x + R.H (budget G a b) y :=
  ⟨R.at_scale ref, R.of_scale_rule (budget G)⟩

end Regularization
end V87
