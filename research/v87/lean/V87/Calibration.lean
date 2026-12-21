import V87.Carry

/-! Propagation of one measured diameter. If a pair of full coordinates
is a diameter, taking two copies gives another diameter. A coordinate
paired with arbitrarily large diameters is paired with every alphabet.
The one-bit approximation error disappears under duplication. -/

open Function Finset Discrete Real
open Fintype (card)

namespace V87.Readings

variable (R : Readings) (A B : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

/-- Shortfall in squared distance for the two coordinates on a rectangle. -/
noncomputable def gap :=
  log (card A) + log (card B) - R.D (Prod.fst : A × B → A) Prod.snd

theorem swap : R.gap A B = R.gap B A := by
  have cmp := R.pull (R.covers _) (R.covers _) (IsBalanced.of_bijective (Equiv.prodComm A B).bijective)
    (Prod.fst : B × A → B) Prod.snd
  change R.D (Prod.snd : A × B → B) Prod.fst = _ at cmp
  unfold gap
  rw [← cmp, R.toMeasurements.symm (R.covers _), add_comm]

private theorem log_prod : log (card (A × B)) = log (card A) + log (card B) := by
  rw [Fintype.card_prod, Nat.cast_mul, log_mul (by positivity) (by positivity)]

theorem square : R.gap (A × A) (B × B) = 2 * R.gap A B := by
  have cmp := R.pull (R.covers _) (R.covers _) (IsBalanced.of_bijective (Equiv.prodProdProdComm A B A B).bijective)
    (Prod.fst : (A × A) × B × B → A × A) Prod.snd
  change R.D (Prod.map (Prod.fst : A × B → A) Prod.fst) (Prod.map Prod.snd Prod.snd) = _ at cmp
  unfold gap
  rw [← cmp, R.double (R.covers _), log_prod, log_prod]
  ring

variable {A B} {C : Type} [Fintype C] [Nonempty C] {R}

theorem split (zero : R.gap A B = 0) {α : Type} (f : A → α) :
    R.D (f ∘ (Prod.fst : A × B → A)) Prod.snd =
      univ.entropy (f ∘ (Prod.fst : A × B → A)) + log (card B) := by
  have whole : R.D (Prod.fst : A × B → A) Prod.snd = log (card (A × B)) := by
    rw [log_prod]; exact (sub_eq_zero.mp zero).symm
  rw [← (isBalanced_snd (α := A) (β := B)).entropy_eq]
  exact R.toMeasurements.coarsen (R.covers _) whole (by rw [isBalanced_fst.entropy_eq, isBalanced_snd.entropy_eq, log_prod])
    fun _ _ e => congrArg f e

private theorem restrict (zero : R.gap A B = 0) {p : A → C} (hp : IsBalanced p) :
    R.gap C B = 0 := by
  have d := R.pull (R.covers _) (R.covers _) (hp.prodMap (isBalanced_id (α := B))) (Prod.fst : C × B → C) Prod.snd
  change R.D (p ∘ (Prod.fst : A × B → A)) Prod.snd = _ at d
  unfold gap
  rw [← d, split zero p, isBalanced_fst.entropy_comp, hp.entropy_eq, sub_self]

/-- Arbitrarily large partners suffice. -/
def Partners (R : Readings) (B : Type) [Fintype B] [Nonempty B] :=
  ∀ n : ℕ, ∃ (C : Type) (_ : Fintype C) (_ : Nonempty C), n ≤ card C ∧ R.gap C B = 0

private theorem twice (h : R.Partners B) : R.Partners (B × B) := by
  intro n
  obtain ⟨C, _, _, bound, z⟩ := h n
  refine ⟨C × C, inferInstance, inferInstance, ?_, by rw [square, z, mul_zero]⟩
  rw [Fintype.card_prod]
  exact bound.trans (Nat.le_mul_of_pos_right _ Fintype.card_pos)

private theorem approximate (h : R.Partners B) (A : Type) [Fintype A] [Nonempty A] :
    R.gap A B ^ 2 ≤ 16 * log 2 * log (card B) := by
  obtain ⟨C, _, _, bound, zero⟩ := h (card A)
  obtain ⟨e, b, c, fg, gf⟩ := one_bit bound
  let f := (Prod.fst : A × C → A)
  let z := fun x => b (e x).1
  let l := (Prod.fst : (A × C) × B → A × C)
  let y := (Prod.snd : (A × C) × B → B)
  have hl : IsBalanced l := isBalanced_fst
  have hf : IsBalanced f := isBalanced_fst
  have hz : IsBalanced (fun x => (e x).1) := isBalanced_fst.comp (.of_bijective e.bijective)
  have xdist : R.D (f ∘ l) y = R.D (Prod.fst : A × B → A) Prod.snd :=
    R.pull (R.covers _) (R.covers _) (hf.prodMap (isBalanced_id (α := B))) (Prod.fst : A × B → A) Prod.snd
  have zdist : R.D (z ∘ l) y = univ.entropy (z ∘ l) + log (card B) := by
    have d := R.pull (R.covers _) (R.covers _) (hz.prodMap (isBalanced_id (α := B)))
      (b ∘ (Prod.fst : C × B → C)) Prod.snd
    change R.D (z ∘ l) y = _ at d
    rw [d, split zero b, hl.entropy_comp, isBalanced_fst.entropy_comp]
    exact congrArg (· + log (card B)) (hz.entropy_comp b).symm
  have near : R.D f z ≤ 4 * log 2 := R.close f z c fg gf
  have move := R.toMeasurements.change (R.covers _) y (f ∘ l) (z ∘ l)
  have hy : univ.entropy y = log (card B) := isBalanced_snd.entropy_eq
  rw [hy, zdist, xdist, hl.entropy_comp, hf.entropy_eq, R.pull (R.covers _) (R.covers _) hl] at move
  have pos : 0 ≤ log (card B) := log_nonneg (by exact_mod_cast Fintype.card_pos (α := B))
  unfold gap
  linarith only [move, mul_le_mul_of_nonneg_left near pos]

private theorem scaled (k : ℕ) (h : R.Partners B) (A : Type) [Fintype A] [Nonempty A] :
    2 ^ k * R.gap A B ^ 2 ≤ 16 * log 2 * log (card B) := by
  induction k generalizing A B with
  | zero => simpa using approximate h A
  | succ k ih =>
    have step := ih (twice h) (A × A)
    rw [square, log_prod] at step
    rw [pow_succ]
    linarith only [step]

theorem partners_all (h : R.Partners B) (A : Type) [Fintype A] [Nonempty A] :
    R.gap A B = 0 := by
  by_contra diff
  have pos : 0 < R.gap A B ^ 2 := sq_pos_of_ne_zero diff
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (16 * log 2 * log (card B) / R.gap A B ^ 2)
    (by norm_num : (1 : ℝ) < 2)
  exact (not_lt.mpr (scaled k h A)) ((div_lt_iff₀ pos).mp hk)

private theorem grow (size : 2 ≤ card A) (z : R.gap A B = 0) : R.Partners B := by
  suffices ∀ n : ℕ, ∃ (C : Type) (_ : Fintype C) (_ : Nonempty C),
      n + 2 ≤ card C ∧ R.gap C B = 0 by
    intro n
    obtain ⟨C, _, _, bound, hz⟩ := this n
    exact ⟨C, inferInstance, inferInstance, by omega, hz⟩
  intro n
  induction n with
  | zero => exact ⟨A, inferInstance, inferInstance, size, z⟩
  | succ n ih =>
    obtain ⟨C, _, _, bound, hz⟩ := ih
    refine ⟨C × C, inferInstance, inferInstance, ?_, ?_⟩
    · rw [Fintype.card_prod]
      exact le_trans (show n + 1 + 2 ≤ (n + 2) * 2 by omega) (Nat.mul_le_mul bound (by omega))
    · have h : R.gap (B × B) (C × C) = 0 := by rw [swap, square, hz, mul_zero]
      rw [swap]
      exact restrict h isBalanced_fst

/-- A single nontrivial calibrated rectangle forces every finite rectangle. -/
theorem rectangles (a : 2 ≤ card A) (b : 2 ≤ card B) (z : R.gap A B = 0)
    (S T : Type) [Fintype S] [Nonempty S] [Fintype T] [Nonempty T] : R.gap S T = 0 := by
  have bt : R.gap B T = 0 := by rw [swap]; exact partners_all (grow a z) T
  exact partners_all (grow b bt) S

/-- The fair coin experiment is sufficient. -/
def Calibrated (R : Readings) : Prop := R.gap (Fin 2) (Fin 2) = 0

theorem independent (hc : R.Calibrated) {α : Type} (f : A → α)
    (B : Type) [Fintype B] [Nonempty B] :
    R.D (f ∘ (Prod.fst : A × B → A)) Prod.snd =
      univ.entropy (f ∘ (Prod.fst : A × B → A)) + log (card B) :=
  split (rectangles (by simp) (by simp) hc A B) f

end V87.Readings
