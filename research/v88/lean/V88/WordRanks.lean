import V88.Children

/-!
Repeated and missing labels are permitted. A word group can be any
subspace contained in its letter constraints. Column spaces are tracked
by their annihilators in the same ambient space as the row factors.
-/

open Finset
open scoped Classical

noncomputable section

namespace V88.Slab

variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

local notation "𝕊" => Submodule K V

variable [Fintype I] [Nontrivial I]

abbrev Word (I : Type) (n : ℕ) := Fin n → I

omit [Nontrivial I] in
theorem word_sum (n : ℕ) (f : Word I (n+1) → ℤ) :
    ∑ u, f u = ∑ i : I, ∑ v : Word I n, f (Fin.cons i v) :=
  ((Fin.consEquiv (fun _ : Fin (n+1) => I)).sum_comp f).symm.trans
    (Fintype.sum_prod_type _)

set_option maxHeartbeats 800000 in
theorem word_bound (n : ℕ) (X P : 𝕊) (U Q : Fin n → I → 𝕊)
    (match0 : ∀ t i, U t i ≤ Q t i)
    (zero : ∀ t, univ.inf (U t) = ⊥) (top : ∀ t, univ.sup (Q t) = ⊤)
    (A B : Word I n → 𝕊) (sub : ∀ w, A w ≤ X) (base : ∀ w, P ≤ B w)
    (left : ∀ w t, A w ≤ U t (w t)) (right : ∀ w t, Q t (w t) ≤ B w) :
    (∑ w, h (A w)) + (∑ w, (h (⊤ : 𝕊) - h (B w))) ≤
      deg I ^ n * free X P + rk X P := by
  induction n generalizing X P with
  | zero =>
    simp only [Fintype.sum_unique, pow_zero, one_mul, free, cost, sub_add_cancel]
    exact add_le_add (monotone (sub _)) (sub_le_sub_left (monotone (base _)) _)
  | succ n ih =>
    let S (i : I) := X ⊓ U 0 i
    let T (i : I) := P ⊔ Q 0 i
    have meet : univ.inf S = ⊥ := by
      apply le_bot_iff.mp
      rw [← zero 0]
      exact Finset.le_inf fun i hi =>
        (Finset.inf_le (f := S) hi).trans inf_le_right
    have join : univ.sup T = ⊤ := by
      apply top_le_iff.mp
      rw [← top 0]
      exact Finset.sup_le fun i hi =>
        le_sup_right.trans (Finset.le_sup (f := T) hi)
    let L (i : I) (w : Word I n) := A (Fin.cons i w)
    let R (i : I) (w : Word I n) := B (Fin.cons i w)
    let a (i) := ∑ w, h (L i w)
    let b (i) := ∑ w, (h (⊤ : 𝕊) - h (R i w))
    rw [word_sum, word_sum n (fun w => h (⊤ : 𝕊) - h (B w)), pow_succ']
    refine aggregate X P S T (fun _ => inf_le_left) (fun _ => le_sup_left)
      (fun i => inf_le_right.trans ((match0 0 i).trans le_sup_right))
      meet join a b _ (one_le_pow₀ deg_ge) ?_
    intro i j _
    refine ih (S i) (T j) (fun t => U t.succ) (fun t => Q t.succ)
      (fun t => match0 t.succ) (fun t => zero t.succ) (fun t => top t.succ)
      (L i) (R j) ?_ ?_ ?_ ?_
    · intro w
      exact le_inf (sub _) (by simpa [L] using left (Fin.cons i w) 0)
    · intro w
      exact sup_le (base _) (by simpa [R] using right (Fin.cons j w) 0)
    · intro w t
      simpa [L] using left (Fin.cons i w) t.succ
    · intro w t
      simpa [R] using right (Fin.cons j w) t.succ

theorem full_bound (n : ℕ) (U Q : Fin n → I → 𝕊)
    (match0 : ∀ t i, U t i ≤ Q t i)
    (zero : ∀ t, univ.inf (U t) = ⊥) (top : ∀ t, univ.sup (Q t) = ⊤)
    (A B : Word I n → 𝕊)
    (left : ∀ w t, A w ≤ U t (w t)) (right : ∀ w t, Q t (w t) ≤ B w) :
    (∑ w, h (A w)) + (∑ w, (h (⊤ : 𝕊) - h (B w))) ≤
      (deg I ^ n + 1) * (Module.finrank K V : ℤ) := by
  have cmp := word_bound n ⊤ ⊥ U Q match0 zero top A B
    (fun _ => le_top) (fun _ => bot_le) left right
  simp only [free, cost, rk, inf_bot_eq] at cmp
  simpa [h, add_mul] using cmp

end V88.Slab
