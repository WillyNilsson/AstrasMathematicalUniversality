import V88.DivisionRolle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Any k distinct positive rays evaluated as m-th powers have
a common zero budget of k-1 on the whole closed interval. -/
namespace V88.Mixture
open Polynomial Finset
noncomputable section

def ray (x : ℝ) : ℝ[X] := 1 + C x * X

def combo (m : ℕ) (I : Finset ℝ) (w : ℝ → ℝ) :=
  ∑ x ∈ I, C (w x) * ray x ^ m

theorem ray_unit {x : ℝ} (h : -1 < x) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (ray x).eval t ≠ 0 := by
  simp only [ray,eval_add,eval_one,eval_mul,eval_C,eval_X]
  apply ne_of_gt
  rcases eq_or_lt_of_le ht.1 with h0|h0
  · simp [← h0]
  · linarith [mul_lt_mul_of_pos_right h h0,ht.2]

theorem ray_diff (m : ℕ) (x y b : ℝ) :
    diff (C b * ray x^(m+1)) (ray y) (m+1) =
      C (((m:ℝ)+1)*b*(x-y)) * ray x^m := by
  have der (z : ℝ) : derivative (ray z) = C z := by simp [ray]
  rw [diff,derivative_C_mul,derivative_pow,der,der,Nat.add_sub_cancel]
  simp only [Nat.cast_add,Nat.cast_one,map_mul,map_sub]
  have e : C x * ray y - ray x*C y = C x-C y := by unfold ray; ring
  linear_combination C ((m:ℝ)+1) * C b * ray x^m * e

theorem combo_diff (m : ℕ) (I : Finset ℝ) (w : ℝ → ℝ) (y : ℝ) :
    diff (combo (m+1) I w) (ray y) (m+1) =
      combo m (I.erase y) (fun x => ((m:ℝ)+1)*w x*(x-y)) := by
  unfold diff combo
  rw [derivative_sum, sum_mul, mul_sum, sum_mul, ← sum_sub_distrib,
      sum_erase _ (a := y) (by simp)]
  exact sum_congr rfl fun x _ => ray_diff m x y _

theorem single (m : ℕ) (w : ℝ → ℝ) (x : ℝ) (hx : -1 < x) (bw : w x ≠ 0) :
    combo m {x} w ≠ 0 ∧
    ∀ S : Finset ℝ, (∀ t ∈ S, t ∈ Set.Icc (0:ℝ) 1) →
      ∑ t ∈ S, (combo m {x} w).rootMultiplicity t < ({x} : Finset ℝ).card := by
  have he (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : (combo m {x} w).eval t ≠ 0 := by
    simp [combo,eval_pow,bw,ray_unit hx t ht]
  have hn : combo m {x} w ≠ 0 := by
    intro e
    simpa [e] using he 0 ⟨le_rfl,zero_le_one⟩
  refine ⟨hn, fun S hs => ?_⟩
  rw [sum_eq_zero (fun t ht => Nat.eq_zero_of_not_pos
    (fun h => he t (hs t ht) ((rootMultiplicity_pos hn).mp h)))]
  simp

theorem zero_budget (m : ℕ) (I : Finset ℝ) (w : ℝ → ℝ)
    (hi : I.Nonempty) (size : I.card ≤ m+1)
    (pos : ∀ i ∈ I, -1 < i) (full : ∀ i ∈ I, w i ≠ 0) :
    combo m I w ≠ 0 ∧
    ∀ S : Finset ℝ, (∀ t ∈ S, t ∈ Set.Icc (0:ℝ) 1) →
      ∑ t ∈ S, (combo m I w).rootMultiplicity t < I.card := by
  induction m generalizing I w with
  | zero =>
    obtain ⟨x,hx⟩ := card_eq_one.mp (Nat.le_antisymm size (card_pos.mpr hi))
    subst I
    exact single 0 w x (pos _ (by simp)) (full _ (by simp))
  | succ m ih =>
    by_cases small : I.card ≤ 1
    · obtain ⟨x,hx⟩ := card_eq_one.mp (Nat.le_antisymm small (card_pos.mpr hi))
      subst I
      exact single (m+1) w x (pos _ (by simp)) (full _ (by simp))
    obtain ⟨y,hy⟩ := hi
    have hc := card_erase_of_mem hy
    let u := fun x => ((m:ℝ)+1)*w x*(x-y)
    have hu (x : ℝ) (h : x ∈ I.erase y) : u x ≠ 0 := by
      obtain ⟨hn,hs⟩ := mem_erase.mp h
      exact mul_ne_zero (mul_ne_zero (by positivity) (full _ hs)) (sub_ne_zero.mpr hn)
    obtain ⟨hn,hb⟩ := ih (I.erase y) u (card_pos.mp (by omega))
      (by omega) (fun x h => pos _ (mem_erase.mp h).2) hu
    have he := combo_diff m I w y
    have hd := ne_of_eq_of_ne he hn
    refine ⟨fun h => hd (by simp [diff,h]), fun S hs => ?_⟩
    obtain ⟨T,ht,hle⟩ := lower_length hd (ray_unit (pos y hy)) S hs
    rw [he] at hle
    exact lt_of_le_of_lt hle (by have := hb T ht; unfold u at this; omega)

theorem three_budget (m : ℕ) (I : Finset ℝ) (w : ℝ → ℝ)
    (hi : I.Nonempty) (size : I.card ≤ m+1)
    (pos : ∀ i ∈ I, -1 < i) (full : ∀ i ∈ I, w i ≠ 0) :
    (combo m I w).rootMultiplicity 0 + (combo m I w).rootMultiplicity 1 +
      (combo m I w).rootMultiplicity (1/2) < I.card := by
  have h := (zero_budget m I w hi size pos full).2 {0, 1, 1/2} (by
    simp only [mem_insert, mem_singleton]
    rintro t (rfl | rfl | rfl) <;> norm_num)
  rw [sum_insert (by norm_num),sum_insert (by norm_num),sum_singleton,← add_assoc] at h
  exact h

end
end V88.Mixture
