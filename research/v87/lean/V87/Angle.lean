import V87.Calibration

/-!
Each auxiliary reading closely follows one signal and is independent of
the other. The CAT(0) quadrilateral inequality combines the two readings.
-/

open Function Discrete Finset

namespace V87.Measurements

/-- Only powers of one radix are needed for auxiliary coordinates.
The independence requirement only compares a function of one coordinate
with the other full coordinate. -/
structure Inputs (R : Measurements) where
  radix : ℕ
  large : 1 < radix
  bins : ∀ n : ℕ, R.On (Fin (radix ^ n))
  independent : ∀ {A B α : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B],
    R.On A → R.On B → ∀ f : A → α,
      R.D (f ∘ (Prod.fst : A × B → A)) Prod.snd =
        univ.entropy (f ∘ (Prod.fst : A × B → A)) + Real.log (Fintype.card B)

def _root_.V87.Readings.inputs {R : Readings} (cal : R.Calibrated) : Inputs R.toMeasurements where
  radix := 2
  large := by decide
  bins _ := R.covers _
  independent := by
    intro A B α _ _ _ _ _ _ f
    exact Readings.independent cal f B


variable {α β Ω ι : Type} [Fintype Ω] [Nonempty Ω]
variable (R : Measurements)

private theorem young {x a b c : ℝ} (pa : 0 < a) (pb : 0 ≤ b) (pc : 0 ≤ c)
    (le : x ^ 2 ≤ 4 * b * c) : x ≤ a * b + c / a := by
  rw [← mul_le_mul_iff_left₀ pa, add_mul, div_mul_cancel₀ _ pa.ne']
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right le (sq_nonneg a), sq_nonneg (a ^ 2 * b - c)]

private theorem near_inner (ok : R.On Ω) (f : Ω → α) (v : Ω → ι) {a : ℝ} (pa : 0 < a) :
    (1 - a) * univ.entropy v - univ.condEntropy v f / a ≤
    univ.entropy f - R.D f v := by
  let z := fun w => (f w, v w)
  have little : R.D z f ≤ univ.condEntropy v f := by
    have le := R.nested (f := z) (g := f) ok fun _ _ e => congrArg Prod.fst e
    unfold z at le
    rwa [entropy_prod_eq, add_sub_cancel_left] at le
  have large := R.nested (f := z) (g := v) ok fun _ _ e => congrArg Prod.snd e
  have pv : 0 ≤ univ.entropy v := expect_nonneg fun _ _ => surprisal_nonneg _
  have move := R.change ok v z f
  have bd := young pa pv (cost_nonneg v f)
    (move.trans (mul_le_mul_of_nonneg_left little (by positivity)))
  linarith

variable {R}

/-- The repaired bin, with an exact right angle to the other reading. -/
private theorem auxiliary (inp : Inputs R) (ok : R.On Ω) [Fintype α] (f : Ω → α) (g : Ω → β)
    {a u : ℝ} (pa : 0 < a) (la : a ≤ 1) (pu : 0 < u) :
    ∃ (m : ℕ) (_ : NeZero m) (b : Ω × Fin m → Fin m),
      R.On (Fin m) ∧ R.D (g ∘ Prod.fst) b = univ.entropy g + univ.entropy b ∧
      (1 - a) * (univ.condEntropy f g - 3 * u - Real.log inp.radix) -
      (Real.log 2 + (variance f g / u ^ 2 + 2 / u) * univ.condEntropy f g) / a ≤
      univ.entropy f - R.D (f ∘ Prod.fst) b := by
  obtain ⟨m, e, ⟨k, pow⟩, pm, keep, lo, _, small⟩ := extract inp.large f g pu
  have om : R.On (Fin m) := by rw [pow]; exact inp.bins k
  have oa := R.prod ok om
  have : NeZero m := ⟨pm.ne'⟩
  let b := Prod.snd ∘ e
  have he := IsBalanced.of_bijective e.bijective
  have bal : IsBalanced b := isBalanced_snd.comp he
  refine ⟨m, this, b, om, ?_, ?_⟩
  · have same : (g ∘ Prod.fst) ∘ e = g ∘ Prod.fst := funext keep
    have move := R.pull oa oa he (g ∘ Prod.fst) Prod.snd
    rw [same, inp.independent ok om g, isBalanced_fst.entropy_comp] at move
    rw [bal.entropy_eq]
    exact move
  · have h := near_inner R oa (f ∘ Prod.fst) b pa
    rw [bal.entropy_eq, Fintype.card_fin, isBalanced_fst.entropy_comp] at h
    exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr la))
      (div_le_div_of_nonneg_right small pa.le)) h

/-- The lower estimate for one source. The error terms will be removed
by applying it to independent repetitions. -/
theorem one_block (inp : Inputs R) (ok : R.On Ω) [Fintype α] [Fintype β] (f : Ω → α) (g : Ω → β)
    {a u : ℝ} (pa : 0 < a) (la : a ≤ 1) (pu : 0 < u) :
    ((1 - a) * (univ.condEntropy f g - 3 * u - Real.log inp.radix) -
      (Real.log 2 + (variance f g / u ^ 2 + 2 / u) * univ.condEntropy f g) / a) +
    ((1 - a) * (univ.condEntropy g f - 3 * u - Real.log inp.radix) -
      (Real.log 2 + (variance g f / u ^ 2 + 2 / u) * univ.condEntropy g f) / a) ≤
    R.D f g := by
  obtain ⟨m, hm, b, om, by_, bx⟩ := auxiliary inp ok f g pa la pu
  obtain ⟨n, hn, c, on_, cx, cy⟩ := auxiliary inp ok g f pa la pu
  have or_ := R.prod ok (R.prod om on_)
  let L : Ω × (Fin m × Fin n) → Ω × Fin m := Prod.map id Prod.fst
  let K : Ω × (Fin m × Fin n) → Ω × Fin n := Prod.map id Prod.snd
  have hl : IsBalanced L := isBalanced_id.prodMap isBalanced_fst
  have hk : IsBalanced K := isBalanced_id.prodMap isBalanced_snd
  let p := (Prod.fst : Ω × (Fin m × Fin n) → Ω)
  have hp : IsBalanced p := isBalanced_fst
  have dL (A : Type) (z : Ω → A) : R.D (z ∘ p) (b ∘ L) = R.D (z ∘ Prod.fst) b :=
    R.pull (R.prod ok om) or_ hl (z ∘ Prod.fst) b
  have dK (A : Type) (z : Ω → A) : R.D (z ∘ p) (c ∘ K) = R.D (z ∘ Prod.fst) c :=
    R.pull (R.prod ok on_) or_ hk (z ∘ Prod.fst) c
  have cmp := R.compare or_ (f ∘ p) (g ∘ p) (b ∘ L) (c ∘ K)
    (by rw [dL, by_, hp.entropy_comp, hl.entropy_comp])
    (by rw [dK, cx, hp.entropy_comp, hk.entropy_comp])
  rw [hp.entropy_comp, hp.entropy_comp, dL, dK, R.pull ok or_ hp] at cmp
  exact (add_le_add bx cy).trans cmp

end V87.Measurements
