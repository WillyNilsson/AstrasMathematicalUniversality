import V87.Repair

/-!
Cost of an exactly independent auxiliary observation. The source has a
uniform presentation on Ω but its two observations may have any finite fibres.
-/

open Function Discrete Finset Real
open scoped Classical BigOperators

namespace V87

variable {α β Ω ι : Type} [Fintype Ω] [Nonempty Ω]

/-- A coarse version of the usual error bound for conditional entropy. -/
theorem error_cost [Fintype ι] [Nonempty ι] (f : Ω → α) (v : Ω → ι) (r : α → ι) :
    univ.condEntropy v f ≤ log 2 +
      univ.prob (fun x => v x ≠ r (f x)) * log (Fintype.card ι) := by
  let m : ℝ := Fintype.card ι
  have pm : 0 < m := by unfold m; positivity
  let L := fun a j => if j ≠ r a then log m else 0
  have weights (a : α) : log (∑ j, exp (-L a j)) ≤ log 2 := by
    refine log_le_log (by positivity) ?_
    have each (j : ι) : exp (-L a j) ≤ (if j = r a then 1 else 0) + 1 / m := by
      unfold L
      by_cases eq : j = r a
      · simp [eq, pm.le]
      · simp [eq, exp_neg, exp_log pm]
    refine (sum_le_sum fun j _ => each j).trans_eq ?_
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    change _ + m * (1 / m) = _
    simp; norm_num
  refine (condEntropy_le_expect (t := fun _ => univ) (by simp) L).trans ?_
  rw [expect_add_distrib, add_comm, prob_eq_expect, expect_mul]
  refine add_le_add ?_ ?_
  · simpa using expect_le_expect (s := univ) fun x _ => weights (f x)
  · exact expect_le_expect fun x _ => by unfold L m; split <;> simp

/-- Variance of the conditional surprisal. -/
noncomputable def variance (f : Ω → α) (g : Ω → β) :=
  𝔼 x, (univ.condSurprisal f g x - univ.condEntropy f g) ^ 2

omit [Nonempty Ω] in
theorem variance_nonneg (f : Ω → α) (g : Ω → β) : 0 ≤ variance f g :=
  expect_nonneg fun _ _ => sq_nonneg _

omit [Nonempty Ω] in
theorem cost_nonneg (f : Ω → α) (g : Ω → β) : 0 ≤ univ.condEntropy f g :=
  expect_nonneg fun _ _ => surprisal_nonneg _

omit [Nonempty Ω] in
private theorem bad_mass (f : Ω → α) (g : Ω → β) {u : ℝ} (pos : 0 < u) :
    univ.prob (fun x => exp (u - univ.condEntropy f g) < (univ.fibre g x).prob (f · = f x)) ≤
      variance f g / u ^ 2 := by
  rw [le_div_iff₀' (by positivity)]
  refine mul_prob_le_expect (f := fun x => (univ.condSurprisal f g x - univ.condEntropy f g) ^ 2)
    (fun _ _ => sq_nonneg _) ?_
  intro x _ tail
  have le := log_lt_log (exp_pos _) tail
  rw [log_exp] at le
  rw [← neg_sq (univ.condSurprisal f g x - univ.condEntropy f g)]
  unfold condSurprisal surprisal
  apply sq_le_sq' <;> linarith

/-- The expected number of bins times the probability threshold is exponentially small. -/
private theorem slack {m u h : ℝ} (pm : 0 < m) (pos : 0 < u)
    (rate : log m ≤ h - 3 * u) :
    m * exp (u - h) / (1 / u) + 1 / u ≤ 2 / u := by
  have low : u ≤ exp u := by linarith [add_one_le_exp u]
  have bd : m * exp (u - h) * u ^ 2 ≤ 1 := calc
    _ ≤ m * exp (u - h) * (exp u) ^ 2 := by gcongr
    _ = exp (log m + (u - h) + (u + u)) := by rw [exp_add, exp_add, exp_add, exp_log pm, sq]
    _ ≤ 1 := exp_le_one_iff.mpr (by linarith)
  field_simp
  nlinarith [bd]

/-- Rounding down to a power of b loses at most log b. This makes the
argument available when the only permitted alphabets have prime-power size. -/
private theorem choose_size {b : ℕ} (pb : 1 < b) {h u : ℝ} (hh : 0 ≤ h) (pos : 0 < u) :
    ∃ m : ℕ, (∃ k : ℕ, m = b ^ k) ∧ 0 < m ∧ h - 3 * u - log b ≤ log m ∧ log m ≤ h ∧
      (m = 1 ∨ log m ≤ h - 3 * u) := by
  have large : 0 < log b := log_pos (by exact_mod_cast pb)
  by_cases small : h - 3 * u ≤ 0
  · exact ⟨1, ⟨0, by simp⟩, Nat.one_pos, by rw [Nat.cast_one, log_one]; linarith,
      by simpa using hh, Or.inl rfl⟩
  let k := ⌊(h - 3 * u) / log b⌋₊
  have high : (k : ℝ) * log b ≤ h - 3 * u :=
    (le_div_iff₀ large).mp (Nat.floor_le (div_nonneg (by linarith) large.le))
  have low : h - 3 * u < ((k : ℝ) + 1) * log b :=
    (div_lt_iff₀ large).mp (Nat.lt_floor_add_one _)
  have eq : log (↑(b ^ k) : ℝ) = (k : ℝ) * log b := by rw [Nat.cast_pow, log_pow]
  exact ⟨b ^ k, ⟨k, rfl⟩, pow_pos (by omega) _, by linarith, by linarith, Or.inr (by linarith)⟩

/-- An independent observation of almost the conditional entropy.
Its value is the second coordinate after a permutation preserving g.
The conditional entropy given f bounds the price of repairing the bins. -/
theorem extract {b : ℕ} (pb : 1 < b) [Fintype α] (f : Ω → α) (g : Ω → β) {u : ℝ} (pos : 0 < u) :
    ∃ (m : ℕ) (e : Equiv.Perm (Ω × Fin m)), (∃ k : ℕ, m = b ^ k) ∧ 0 < m ∧
      (∀ x, g (e x).1 = g x.1) ∧
      univ.condEntropy f g - 3 * u - log b ≤ log m ∧ log m ≤ univ.condEntropy f g ∧
      univ.condEntropy (fun x => (e x).2) (fun x => f x.1) ≤
        log 2 + (variance f g / u ^ 2 + 2 / u) * univ.condEntropy f g := by
  let h := univ.condEntropy f g
  have hh : 0 ≤ h := cost_nonneg f g
  obtain ⟨m, pow, pm, lower, upper, choice⟩ := choose_size (u := u) pb hh pos
  have : NeZero m := ⟨pm.ne'⟩
  have pos' : 0 ≤ variance f g / u ^ 2 + 2 / u :=
    add_nonneg (div_nonneg (variance_nonneg f g) (sq_nonneg _)) (by positivity)
  rcases choice with trivial | rate
  · subst m
    refine ⟨_, Equiv.refl _, pow, pm, fun _ => rfl, lower, upper, ?_⟩
    refine (error_cost (fun x : Ω × Fin 1 => f x.1) Prod.snd (fun _ => 0)).trans ?_
    simpa using mul_nonneg pos' hh
  obtain ⟨r, hr⟩ := choose_bins (Fin m) f g (t := exp (u - h)) (by positivity)
    (show 0 < 1 / u by positivity)
  rw [Fintype.card_fin] at hr
  obtain ⟨e, keep, repair_le⟩ := repair (r ∘ f) g
  refine ⟨_, e, pow, pm, keep, lower, upper, ?_⟩
  refine (error_cost _ _ r).trans ?_
  rw [Fintype.card_fin]
  have cost := (repair_le.trans hr).trans
    (add_le_add (bad_mass f g pos) (slack (by positivity) pos rate))
  exact add_le_add le_rfl (mul_le_mul cost upper (log_nonneg (by exact_mod_cast pm)) pos')

end V87
