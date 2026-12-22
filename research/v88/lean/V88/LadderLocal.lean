import V88.LadderTail

/-! Any vector of local contributions between zero and one with a
unit entry. The valuation filter clips each entry from below. -/
namespace V88.Ladder
open Finset Real
noncomputable section

variable {ι : Type*}

def rest (I : Finset ι) (x : ι → ℝ) (p n : ℕ) :=
  log (∑ i ∈ I, max (x i) (weight p (multiplicity p n))) - log (∑ i ∈ I, x i)

theorem log_cost {A B : ℝ} (one : 1 ≤ A) (ge : A ≤ B) :
    0 ≤ log B - log A ∧ log B - log A ≤ B-A := by
  have pos := zero_lt_one.trans_le one
  have b := pos.trans_le ge
  refine ⟨sub_nonneg.mpr (log_le_log pos ge),?_⟩
  rw [← log_div b.ne' pos.ne']
  apply le_trans (log_le_sub_one_of_pos (div_pos b pos))
  rw [sub_le_iff_le_add,div_le_iff₀ pos]
  nlinarith [mul_le_mul_of_nonneg_right one (sub_nonneg.mpr ge)]

theorem rest_bound (I : Finset ι) (x : ι → ℝ) (p n : ℕ)
    (nn : ∀ i ∈ I, 0 ≤ x i) (one : 1 ≤ ∑ i ∈ I, x i) :
    0 ≤ rest I x p n ∧ rest I x p n ≤ I.card * weight p (multiplicity p n) := by
  let w := weight p (multiplicity p n)
  have w0 : 0 ≤ w := by unfold w weight; positivity
  have h := log_cost one (sum_le_sum (fun i _ => le_max_left (x i) w))
  refine ⟨h.1,h.2.trans ?_⟩
  rw [← sum_sub_distrib,← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro i hi
  rw [sub_le_iff_le_add]
  exact max_le (le_add_of_nonneg_left w0) (le_add_of_nonneg_right (nn i hi))

theorem first (I : Finset ι) (x : ι → ℝ) {p n : ℕ}
    (hp : p.Prime) (lt : n < p) (le : ∀ i ∈ I, x i ≤ 1) :
    rest I x p n = log I.card - log (∑ i ∈ I, x i) := by
  have he (i : ι) (hi : i ∈ I) : max (x i) (weight p (multiplicity p n)) = 1 := by
    rw [before hp lt,weight,pow_zero,max_eq_right (le i hi)]
  rw [rest,sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one]

theorem local_control (I : Finset ι) (x : ι → ℝ) {p B : ℕ}
    (hp : p.Prime) (pb : p ≤ B) (nn : ∀ i ∈ I, 0 ≤ x i)
    (le : ∀ i ∈ I, x i ≤ 1) (one : 1 ≤ ∑ i ∈ I, x i) :
    let a := (∑ n ∈ Ico 1 B, inc n * rest I x p n) -
      log p * (log I.card - log (∑ i ∈ I, x i))
    0 ≤ a ∧ a ≤ I.card/((p:ℝ)^2-1) := by
  have hfirst : (∑ n ∈ Ico 1 p, inc n * rest I x p n) =
      log p * (log I.card - log (∑ i ∈ I, x i)) := by
    have e (i : ℕ) (hi : i ∈ Ico 1 p) : inc i * rest I x p i =
        inc i * (log I.card - log (∑ i ∈ I, x i)) := by
      rw [first I x hp (mem_Ico.mp hi).2 le]
    rw [sum_congr rfl e,← sum_mul,inc_sum hp.one_lt.le,Nat.cast_one,log_one,sub_zero]
  dsimp only
  rw [← sum_Ico_consecutive _ hp.one_lt.le pb,hfirst,add_sub_cancel_left]
  refine ⟨sum_nonneg (fun i hi => mul_nonneg (inc_pos (hp.pos.trans_le (mem_Ico.mp hi).1)).le
    (rest_bound I x p i nn one).1),?_⟩
  exact tail hp _ (Nat.cast_nonneg _) _ (fun i _ => (rest_bound I x p i nn one).2)

theorem rank_control (I : Finset ι) (x : ι → ℝ) {p B : ℕ}
    (hp : p.Prime) (pb : p ≤ B) (nn : ∀ i ∈ I, 0 ≤ x i)
    (le : ∀ i ∈ I, x i ≤ 1)
    {r : ℝ} (unit : 1 ≤ r) (lo : r ≤ ∑ i ∈ I, x i)
    (hi : (∑ i ∈ I, x i) - r ≤ I.card/(p:ℝ)^2) :
    |(∑ n ∈ Ico 1 B, inc n * rest I x p n) -
      log p * (log I.card - log r)| ≤ I.card * major p := by
  have ⟨l,u⟩ := local_control I x hp pb nn le (unit.trans lo)
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hl := log_nonneg (show (1:ℝ) ≤ p by linarith)
  have a := mul_le_mul_of_nonneg_left ((log_cost unit lo).2.trans hi) hl
  have b := mul_nonneg hl (log_cost unit lo).1
  have e : (I.card:ℝ) * major p =
      log p * (I.card/(p:ℝ)^2) + I.card/((p:ℝ)^2-1) := by unfold major; ring
  have d : 0 ≤ (I.card:ℝ)/((p:ℝ)^2-1) := div_nonneg (Nat.cast_nonneg _) (by nlinarith)
  rw [e,abs_le]
  constructor <;> linarith

end
end V88.Ladder
