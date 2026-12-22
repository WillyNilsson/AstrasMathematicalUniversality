import V87.Copies

/-!
For a family of readings in the sense of Geometry.lean, one calibration
by two independent fair bits is necessary and sufficient for the universal
variation-of-information lower bound. No uniformity of the observations
or general independence law is assumed.
-/

open Function Discrete Finset

namespace V87.Measurements

private theorem drop_constant {h d c : ℝ} (le : ∀ k : ℕ, 2 ^ k * h - c ≤ 2 ^ k * d) :
    h ≤ d := by
  by_contra! contra
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (c / (h - d)) (by norm_num : (1 : ℝ) < 2)
  linarith [(div_lt_iff₀ (sub_pos.mpr contra)).mp hk, le k]

/-- With accuracy a fixed, the total correction below is independent of n. -/
private noncomputable def correction (h v a loss : ℝ) :=
  (1 - a) * loss + (Real.log 2 + (v / a ^ 2 + 2 / a) * h) / a

private theorem scale {n a : ℝ} (pn : 0 < n) (pa : 0 < a) (h v loss : ℝ) :
    (1 - a) * (n * h - 3 * (a * n) - loss) -
      (Real.log 2 + (n * v / (a * n) ^ 2 + 2 / (a * n)) * (n * h)) / a =
    n * ((1 - a) * (h - 3 * a)) - correction h v a loss := by
  unfold correction
  field_simp
  ring

variable {R : Measurements}
variable {α β Ω γ : Type} [Fintype Ω] [Nonempty Ω]

private theorem at_accuracy (inp : Inputs R) (ok : R.On Ω) [Fintype α] [Fintype β] (f : Ω → α) (g : Ω → β)
    {a : ℝ} (pa : 0 < a) (la : a ≤ 1) :
    (1 - a) * (univ.condEntropy f g + univ.condEntropy g f - 6 * a) ≤
      R.D f g := by
  apply drop_constant (c := correction (univ.condEntropy f g) (variance f g) a (Real.log inp.radix) +
    correction (univ.condEntropy g f) (variance g f) a (Real.log inp.radix))
  intro k
  obtain ⟨_, _, _, _, _, _, _, p, q, valid, pq, qp, vp, vq, d⟩ := copies R ok f g k
  have pn : (0 : ℝ) < 2 ^ k := by positivity
  have bound := one_block inp valid p q pa la (mul_pos pa pn)
  rw [pq, qp, vp, vq, d, scale pn pa, scale pn pa] at bound
  linarith

/-- Two arbitrary observations on the same uniform finite source.
Their outputs need not be uniform or comparable. -/
theorem variation (inp : Inputs R) (ok : R.On Ω) [Fintype α] [Fintype β] (f : Ω → α) (g : Ω → β) :
    univ.condEntropy f g + univ.condEntropy g f ≤
      R.D f g := by
  let h := univ.condEntropy f g + univ.condEntropy g f
  apply drop_constant (c := h + 6)
  intro k
  let n := (2 : ℝ) ^ k
  have pn : (1 : ℝ) ≤ n := one_le_pow₀ (by norm_num)
  have pn' : 0 < n := by linarith
  have bd := at_accuracy inp ok f g (a := 1 / n) (by positivity) (one_div_le_one_div_of_le
    (by norm_num : (0 : ℝ) < 1) pn |>.trans (by norm_num))
  change (1 - 1 / (n : ℝ)) * (h - 6 * (1 / n)) ≤ _ at bd
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bd pn'.le)
  change (n : ℝ) * h - (h + 6) ≤ _
  field_simp
  linarith

/-- No finiteness hypothesis on the output types. -/
theorem finite_pair (inp : Inputs R) (ok : R.On Ω) (f : Ω → α) (g : Ω → β) :
    2 * univ.entropy (fun t => (f t, g t)) - univ.entropy f - univ.entropy g ≤ R.D f g := by
  classical
  let p := Set.rangeFactorization f
  let q := Set.rangeFactorization g
  let : Fintype (Set.range f) := Fintype.ofFinite _
  let : Fintype (Set.range g) := Fintype.ofFinite _
  have entropy_eq {A B : Type} {v : Ω → A} {w : Ω → B} (h : ∀ i j, v i = v j ↔ w i = w j) :
      univ.entropy v = univ.entropy w :=
    le_antisymm (Finset.entropy_le_of_factorsThrough fun i j => (h i j).mpr)
      (Finset.entropy_le_of_factorsThrough fun i j => (h i j).mp)
  have pq : univ.entropy (fun t => (p t, q t)) = univ.entropy (fun t => (f t, g t)) :=
    entropy_eq (by simp [p, q, Subtype.ext_iff])
  have qp : univ.entropy (fun t => (q t, p t)) = univ.entropy (fun t => (f t, g t)) :=
    entropy_eq (by simp [p, q, Subtype.ext_iff, and_comm])
  have pf : univ.entropy p = univ.entropy f := entropy_eq (fun _ _ => Subtype.ext_iff)
  have qg : univ.entropy q = univ.entropy g := entropy_eq (fun _ _ => Subtype.ext_iff)
  rw [entropy_prod_eq] at pq qp
  have le := variation inp ok p q
  obtain ⟨P, _, _, _, _, r, d, _⟩ := R.realize Ω ok
  have reduced {A : Type} (v : Ω → A) : r (Set.rangeFactorization v) = r v := by
    have bd := R.nested (f := Set.rangeFactorization v) (g := v) ok
      fun _ _ e => congrArg Subtype.val e
    rw [d, entropy_eq (v := Set.rangeFactorization v) (w := v) (fun _ _ => Subtype.ext_iff),
      sub_self] at bd
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm bd (sq_nonneg _)))
  have eq : R.D p q = R.D f g := by
    unfold p q
    rw [d, d, reduced, reduced]
  linarith

theorem refinement (inp : Inputs R) (ok : R.On Ω) {f : Ω → α} {g : Ω → β} (sub : g.FactorsThrough f) :
    R.D f g = univ.entropy f - univ.entropy g := by
  have le : univ.entropy f ≤ univ.entropy (fun t => (f t, g t)) :=
    Finset.entropy_le_of_factorsThrough fun _ _ e => congrArg Prod.fst e
  exact le_antisymm (R.nested ok sub) (by linarith [finite_pair inp ok f g])

end V87.Measurements

namespace V87.Readings

variable {α β Ω : Type} [Fintype Ω] [Nonempty Ω] {R : Readings}

theorem finite_pair (cal : R.Calibrated) (f : Ω → α) (g : Ω → β) :
    2 * univ.entropy (fun t => (f t, g t)) - univ.entropy f - univ.entropy g ≤ R.D f g :=
  Measurements.finite_pair (inputs cal) (R.covers _) f g

theorem variation (cal : R.Calibrated) [Fintype α] [Fintype β] (f : Ω → α) (g : Ω → β) :
    univ.condEntropy f g + univ.condEntropy g f ≤ R.D f g :=
  Measurements.variation (inputs cal) (R.covers _) f g

/-- An equivalence formulated on the original finite readings, including all
nonuniform outputs and without an ambient common space across sources. -/
theorem calibration_iff (R : Readings) : R.Calibrated ↔
    ∀ {Ω α β : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → α) (g : Ω → β),
      2 * univ.entropy (fun t => (f t, g t)) - univ.entropy f - univ.entropy g ≤ R.D f g := by
  refine ⟨fun h _ _ _ _ _ f g => finite_pair h f g, ?_⟩
  intro all
  have bd := all (Prod.fst : Fin 2 × Fin 2 → Fin 2) Prod.snd
  have top := R.toMeasurements.upper (R.covers _) (Prod.fst : Fin 2 × Fin 2 → Fin 2) Prod.snd
  change 2 * univ.entropy (id : Fin 2 × Fin 2 → _) - _ - _ ≤ _ at bd
  rw [isBalanced_id.entropy_eq, isBalanced_fst.entropy_eq, isBalanced_snd.entropy_eq,
    Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at bd
  rw [isBalanced_fst.entropy_eq, isBalanced_snd.entropy_eq] at top
  unfold Calibrated gap
  linarith

end V87.Readings
