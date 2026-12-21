import V87.Arena

/-!
For independent uniform A,B, read X=(g(A),B). Shift the second
coordinate to C=B-f(A) and call the new reading Y=(g(A),C).
The information missing in either direction is H(f | g).
-/

open Function Finset Real Discrete
open OAI.NumberTheory.Transcendence.PeriodBounds

namespace V87

variable {Ω α β : Type}

theorem cond_zero [Fintype Ω] {f : Ω → α} {g : Ω → β} :
    univ.condEntropy f g = 0 ↔ f.FactorsThrough g := by
  classical
  constructor
  · intro h x y same
    have pt := (Finset.expect_eq_zero_iff_of_nonneg
      (s := (univ : Finset Ω)) (f := univ.condSurprisal f g)
      (fun _ _ => surprisal_nonneg _)).mp h x (mem_univ x)
    by_contra diff
    let s := univ.fibre g x
    have pos : 0 < s.prob (f · = f x) := prob_pos (ω := x) (by simp [s]) rfl
    have small : s.prob (f · = f x) < 1 := by
      have hy : y ∈ s := by simp [s, same]
      have sub : s.filter (f · = f x) ⊂ s :=
        ⟨filter_subset _ _, fun le => diff (mem_filter.mp (le hy)).2.symm⟩
      have sz : (0 : ℝ) < #s := by exact_mod_cast card_pos.mpr ⟨y, hy⟩
      rw [Finset.prob, div_lt_one sz]
      exact_mod_cast card_lt_card sub
    exact (ne_of_gt (neg_pos.mpr (Real.log_neg pos small))) pt
  · intro h
    have le : univ.entropy (fun t => (g t, f t)) ≤ univ.entropy g :=
      Finset.entropy_le_of_factorsThrough fun _ _ e => Prod.ext e (h e)
    rw [entropy_prod_eq] at le
    linarith [cost_nonneg f g]

namespace Shear

variable {B : Type} [AddCommGroup B] (f : Ω → B) (g : Ω → α)

/-- The original reading and the shifted reading. -/
def before (g : Ω → α) : Ω × B → α × B := Prod.map g id
def after : Ω × B → α × B := before g ∘ shear f
def target (x : Ω × B) := x.2 - f x.1

theorem after_apply (w : Ω × B) : after f g w = (g w.1, w.2 - f w.1) := rfl

theorem factor (h : f.FactorsThrough g) :
    ∀ x y, before (B := B) g x = before g y ↔ after f g x = after f g y := by
  intro x y
  simp only [before, Prod.map, id_eq, after_apply, Prod.mk.injEq]
  exact and_congr_right fun e => by rw [h e, sub_left_inj]

variable [Fintype Ω] [Nonempty Ω] [Fintype B]

theorem before_entropy : univ.entropy (before (B := B) g) =
    univ.entropy g + log (Fintype.card B) := by
  unfold before
  rw [entropy_prodMap]
  exact congrArg₂ (· + ·) (isBalanced_fst.entropy_comp g) isBalanced_snd.entropy_eq

theorem same_entropy : univ.entropy (after f g) = univ.entropy (before (B := B) g) :=
  (IsBalanced.of_bijective (shear f).bijective).entropy_comp _

theorem target_entropy : univ.entropy (target f) = log (Fintype.card B) :=
  (isBalanced_snd.comp (IsBalanced.of_bijective (shear f).bijective)).entropy_eq

theorem joint : univ.entropy (fun t => (before g t, after f g t)) =
    univ.entropy (before (B := B) g) + univ.condEntropy f g := by
  let r := fun a => (g a, f a)
  have both : univ.entropy (fun t => (before g t, after f g t)) =
      univ.entropy (before (B := B) r) := by
    have eq (x y : Ω × B) :
        (before g x, after f g x) = (before g y, after f g y) ↔ before r x = before r y := by
      simp only [before, Prod.map, id_eq, after_apply, Prod.mk.injEq, r]
      constructor
      · rintro ⟨⟨a, b⟩, _, c⟩
        rw [b, sub_right_inj] at c
        exact ⟨⟨a, c⟩, b⟩
      · rintro ⟨⟨a, c⟩, b⟩
        exact ⟨⟨a, b⟩, a, by rw [b, c]⟩
    exact le_antisymm (Finset.entropy_le_of_factorsThrough fun x y => (eq x y).mpr)
      (Finset.entropy_le_of_factorsThrough fun x y => (eq x y).mp)
  rw [both, before_entropy, before_entropy]
  unfold r
  rw [entropy_prod_eq]
  ring

theorem joint_target : univ.entropy (fun t => (before g t, target f t)) =
    univ.entropy (before (B := B) g) + univ.condEntropy f g := by
  rw [← joint f g]
  apply le_antisymm
  · exact Finset.entropy_le_of_factorsThrough fun _ _ e =>
      Prod.ext (Prod.mk.inj e).1 (congrArg (fun z : α × B => z.2) (Prod.mk.inj e).2)
  · apply Finset.entropy_le_of_factorsThrough
    intro i j e
    have gi : g i.1 = g j.1 := congrArg (fun z : α × B => z.1) (Prod.mk.inj e).1
    simp only [after_apply]
    exact Prod.ext (Prod.mk.inj e).1 (Prod.ext gi (Prod.mk.inj e).2)

end Shear
end V87
