import V88.Axis

/-!
Coordinatewise binary expansion of arbitrary zero-one tests of an array.
A common expansion is chosen at each axis as a function of its row.
Every digit choice obeys the simultaneous Frobenius estimate.
-/

open Finset Real
open Fintype (card)
open scoped Classical

noncomputable section

namespace V88.Axis

variable {V J X : Type} [Fintype V] [DecidableEq V] [Fintype J] [Fintype X]
    {I : V → Type} [∀ v, Fintype (I v)]

abbrev Rules (I : V → Type) (L : ℕ) :=
  ∀ v, (I v → Bool) → Fin (L+1) → I v → ℤ

abbrev Tests (J X : Type) (I : V → Type) (L : ℕ) :=
  J × X × (∀ v, I v) × (V → Fin (L+1))

def rows {L : ℕ} (u : ∀ v, X → I v → Bool) (D : Rules I L)
    (o : X) (r : V → Fin (L+1)) (v : V) := D v (u v o) (r v)

/-- Retain all the already selected rows, and simultaneously test every
fibre for every old combination of digits. -/
theorem stage (x : J → (∀ v, I v) → ℂ) (u : ∀ v, X → I v → Bool)
    {a : ℝ} (pos : 0 < a) (L : ℕ)
    (many : 4 * (card (Tests J X I L) : ℝ) ≤ exp (a ^ 2 / 2))
    (width : ∀ v, √(card (I v)) ≤ (2:ℝ)^L) (S : Finset V) :
    ∃ D : Rules I L, (∀ v ∈ S, ∀ b, Signs.Code b L (D v b)) ∧
      ∀ j o t r, ‖applyRows S t (x j) (rows u D o r)‖ ^ 2 ≤
        ((1+a)^2)^#S * slice S t (fun w => ‖x j w‖ ^ 2) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ _ _ => 0, by simp, fun j o t r => ?_⟩
    simp [applyRows]
  | @insert v S hv ih =>
    obtain ⟨D, valid, current⟩ := ih
    let fibres (z : Tests J X I L) (i : I v) :=
      applyRows S (Function.update z.2.2.1 v i) (x z.1) (rows u D z.2.1 z.2.2.2)
    choose d code ok using fun b : I v → Bool =>
      Signs.complex_masks fibres pos many b L (width v)
    let E : Rules I L := Function.update D v d
    have first : E v = d := Function.update_self ..
    have keep (w) (h : w ∈ S) : E w = D w :=
      Function.update_of_ne (show w ≠ v from fun eq => hv (eq ▸ h)) _ _
    refine ⟨E, ?_, ?_⟩
    · intro w hw b
      rcases mem_insert.mp hw with rfl | mem
      · rw [first]
        exact code b
      · rw [keep w mem]
        exact valid w mem b
    intro j o t r
    let z : Tests J X I L := (j,o,t,r)
    have old : (fun i => applyRows S (Function.update t v i) (x j) (rows u E o r)) =
        fibres z := by
      funext i
      exact rows_eq S (Function.update t v i) (x j) (rows u E o r) (rows u D o r) (by intro w h; simp only [rows, keep w h])
    rw [one_more S hv, old, show rows u E o r v = d (u v o) (r v) by
      simp only [rows, first]]
    refine (ok (u v o) (r v) z).trans ?_
    rw [card_insert_of_notMem hv, pow_succ' ((1 + a)^2) #S, mul_assoc ((1 + a)^2), insert_sum S hv,
      mul_sum _ _ (((1 + a)^2)^#S),
      Signs.energy]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
      current j o (Function.update t v i) r) (sq_nonneg _)

/-- The same integer masks work at all embeddings, outputs and digit tuples. -/
theorem simultaneous [∀ v, Nonempty (I v)]
    (x : J → (∀ v, I v) → ℂ) (u : ∀ v, X → I v → Bool)
    {a : ℝ} (pos : 0 < a) (L : ℕ)
    (many : 4 * (card (Tests J X I L) : ℝ) ≤ exp (a ^ 2 / 2))
    (width : ∀ v, √(card (I v)) ≤ (2:ℝ)^L) :
    ∃ D : Rules I L, (∀ v b, Signs.Code b L (D v b)) ∧
      ∀ j o r, ‖∑ t, (∏ v, (rows u D o r v (t v) : ℂ)) * x j t‖ ^ 2 ≤
        ((1+a)^2)^card V * Signs.energy (x j) := by
  obtain ⟨D,h,c⟩ := stage x u pos L many width univ
  refine ⟨D, fun v => h v (mem_univ _), fun j o r => ?_⟩
  let t (v : V) := Classical.arbitrary (I v)
  simpa only [applyRows, slice_full, card_univ, Signs.energy] using c j o t r

end V88.Axis
