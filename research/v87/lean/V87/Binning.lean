import Lib.Entropy.Basic

/-!
A finite random bin estimate. Each entry in the table is chosen independently
and uniformly. The only probabilistic input is the two-entry collision count.
-/

open Function Discrete Finset Real
open scoped Classical BigOperators

namespace V87

variable {α β Ω ι : Type} [Fintype α] [Fintype ι] [Nonempty ι]

theorem bin_collision {a b : α} (ne : b ≠ a) :
    (𝔼 r : (α → ι), if r a = r b then (1 : ℝ) else 0) = 1 / Fintype.card ι := by
  let e := Equiv.piSplitAt a (fun _ => ι)
  have change := (IsBalanced.of_bijective e.bijective).expect_comp
    (fun p => if p.1 = p.2 ⟨b, ne⟩ then (1 : ℝ) else 0)
  rw [← univ_product_univ, expect_product, expect_comm] at change
  refine change.trans ?_
  simp [expect_eq_sum_div_card]

private noncomputable def bin (w : α → ℝ) (r : α → ι) (j : ι) :=
  ∑ a, w a * (if r a = j then 1 else 0)

omit [Nonempty ι] in
private theorem bin_sum (w : α → ℝ) (r : α → ι) :
    ∑ j, bin w r j = ∑ a, w a := by
  simp only [bin]
  rw [sum_comm]
  simp

omit [Nonempty ι] in
private theorem bin_square (w : α → ℝ) (r : α → ι) :
    ∑ j, (bin w r j) ^ 2 = ∑ a, ∑ b, (w a * w b) * (if r a = r b then 1 else 0) := by
  simp only [bin, sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (r b)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private theorem bin_variance (w : α → ℝ) :
    (𝔼 r : (α → ι), ∑ j, (bin w r j - (∑ a, w a) / Fintype.card ι) ^ 2) ≤ ∑ a, (w a) ^ 2 := by
  let m : ℝ := Fintype.card ι
  have pm : 0 < m := by unfold m; positivity
  let s := ∑ a, w a
  have center (r : α → ι) :
      ∑ j, (bin w r j - s / m) ^ 2 = (∑ j, (bin w r j) ^ 2) - s ^ 2 / m := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      bin_sum, sum_const, card_univ, nsmul_eq_mul]
    change _ - 2 * s * (s / m) + m * _ = _
    field_simp
    ring
  change (𝔼 r : (α → ι), ∑ j, (bin w r j - s / m) ^ 2) ≤ _
  simp only [center, expect_sub_distrib, expect_const univ_nonempty, bin_square]
  rw [sub_le_iff_le_add, show s ^ 2 / m = ∑ a, ∑ b, (w a * w b) * (1 / m) by
        simp [s, ← sum_mul, ← mul_sum, sq, div_eq_mul_inv, mul_assoc],
      ← sum_add_distrib, expect_sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [expect_sum_comm, show w a ^ 2 = ∑ b, if a = b then (w b)^2 else 0 by simp,
    ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  rw [← mul_expect]
  by_cases ne : b = a
  · subst b
    simp [sq]
    exact mul_nonneg (mul_self_nonneg _) (by positivity)
  · simp [bin_collision ne, Ne.symm ne, m]

/-- The expected excess above the uniform capacities on one row.
We discard atoms larger than t before taking the second moment. -/
private theorem bins_bound (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (total : ∑ a, p a = 1)
    {t δ : ℝ} (ht : 0 ≤ t) (hd : 0 < δ) :
    (𝔼 r : (α → ι), ∑ j, max (bin p r j - 1 / Fintype.card ι) 0) ≤
      (∑ a, p a * if t < p a then 1 else 0) + (Fintype.card ι * t / δ + δ) := by
  let m : ℝ := Fintype.card ι
  have pm : 0 < m := by unfold m; positivity
  let w := fun a => if t < p a then 0 else p a
  have hw (a) : 0 ≤ w a ∧ w a ≤ p a ∧ w a ≤ t := by unfold w; split <;> grind
  have sw : ∑ a, w a ≤ 1 := total ▸ sum_le_sum (s := univ) (fun a _ => (hw a).2.1)
  have ss : ∑ a, w a ^ 2 ≤ t := calc
    _ ≤ ∑ a, t * w a := sum_le_sum fun a _ => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hw a).2.2 (hw a).1
    _ ≤ t := by rw [← mul_sum]; exact mul_le_of_le_one_right ht sw
  let d := fun (r : α → ι) j => bin w r j - (∑ a, w a) / m
  have dev (r : α → ι) (j : ι) :
      max (bin p r j - 1 / m) 0 ≤
        bin p r j - bin w r j + (m / δ * d r j ^ 2 + δ / m) := by
    have le : bin w r j ≤ bin p r j := sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (hw a).2.1 (by split <;> simp)
    have quad : d r j ≤ m / δ * d r j ^ 2 + δ / m := by
      field_simp
      nlinarith [sq_nonneg (m * d r j - δ), sq_nonneg (m * d r j), sq_nonneg δ]
    apply max_le
    · have h := div_le_div_of_nonneg_right sw pm.le
      unfold d at quad
      linarith
    · exact add_nonneg (sub_nonneg.mpr le) (by positivity)
  have per (r : α → ι) :
      ∑ j, max (bin p r j - 1 / m) 0 ≤
      (∑ a, p a * if t < p a then 1 else 0) + (m / δ * (∑ j, d r j ^ 2) + δ) := by
    refine (sum_le_sum fun j _ => dev r j).trans_eq ?_
    have last : ∑ _ : ι, δ / m = δ := by
      rw [sum_const, card_univ, nsmul_eq_mul]; exact mul_div_cancel₀ _ pm.ne'
    rw [sum_add_distrib, sum_sub_distrib, bin_sum, bin_sum, ← sum_sub_distrib,
      sum_add_distrib, ← mul_sum, last]
    congr 1
    exact sum_congr rfl fun a _ => by unfold w; split <;> simp
  refine (expect_le_expect (s := univ) fun r _ => per r).trans ?_
  rw [expect_add_distrib, expect_const univ_nonempty, expect_add_distrib,
    expect_const univ_nonempty, ← mul_expect]
  apply add_le_add le_rfl
  apply add_le_add _ le_rfl
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((bin_variance w (ι := ι)).trans ss) pm.le) hd.le

/-- Excess of the bin probabilities above the uniform capacities. -/
noncomputable def excess (s : Finset Ω) (b : Ω → ι) :=
  ∑ j, max (s.prob (b · = j) - 1 / Fintype.card ι) 0

/-- Expected excess is bounded by the mass of the heavy atoms plus
a term that is small when the number of bins is below the reciprocal threshold. -/
theorem row_bound {s : Finset Ω} (hs : s.Nonempty) (f : Ω → α)
    {t δ : ℝ} (ht : 0 ≤ t) (hd : 0 < δ) :
    (𝔼 r : (α → ι), excess s (r ∘ f)) ≤
      s.prob (fun x => t < s.prob (f · = f x)) + (Fintype.card ι * t / δ + δ) := by
  let p := fun a => s.prob (f · = a)
  have bin_eq (r : α → ι) (j : ι) : s.prob ((r ∘ f) · = j) = bin p r j := by
    rw [prob_eq_expect]
    exact expect_comp_eq_sum (X := f) (t := univ) (by simp)
      (fun a => if r a = j then 1 else 0)
  have tail : s.prob (fun x => t < s.prob (f · = f x)) =
      ∑ a, p a * if t < p a then 1 else 0 := by
    rw [prob_eq_expect]
    exact expect_comp_eq_sum (X := f) (t := univ) (by simp)
      (fun a => if t < p a then 1 else 0)
  simp only [excess, bin_eq, tail]
  exact bins_bound p (fun _ => prob_nonneg) (sum_prob_eq_one hs (by simp)) ht hd

variable [Fintype Ω] [Nonempty Ω]

/-- A single table works on average over all fibres of the side information. -/
theorem choose_bins (ι : Type) [Fintype ι] [Nonempty ι] (f : Ω → α) (g : Ω → β)
    {t δ : ℝ} (ht : 0 ≤ t) (hd : 0 < δ) :
    ∃ r : α → ι, (𝔼 x, excess (univ.fibre g x) (r ∘ f)) ≤
      univ.prob (fun x => t < (univ.fibre g x).prob (f · = f x)) +
        (Fintype.card ι * t / δ + δ) := by
  suffices (𝔼 r : (α → ι), 𝔼 x, excess (univ.fibre g x) (r ∘ f)) ≤
      univ.prob (fun x => t < (univ.fibre g x).prob (f · = f x)) +
        (Fintype.card ι * t / δ + δ) by
    obtain ⟨r, _, le⟩ := exists_le_of_expect_le univ_nonempty this
    exact ⟨r, le⟩
  rw [expect_comm]
  refine (expect_le_expect fun x hx => row_bound (ι := ι) (fibre_nonempty hx (X := g))
    f ht hd).trans_eq ?_
  rw [expect_add_distrib, expect_const univ_nonempty]
  exact congrArg (· + _) (expect_prob_fibre g fun s x => t < s.prob (f · = f x))

end V87
