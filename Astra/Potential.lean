module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# A greedy bound on the number of deficient rows

Choose one target label at a time. Charge a row an exponentially
decreasing weight until it is complete. A single label earns at least the
average available weight, even though different rows need not be independent.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Real
open scoped Classical
noncomputable section

variable {Y : Type} [Fintype Y] {p c : ℝ} {u q s M P a : ℕ}

theorem mostWeight [Nonempty Y] (w : Y → ℝ) (nn : ∀ y, 0 ≤ w y) (A : Y → Finset Y)
    (many : ∀ y, p * Fintype.card Y ≤ (A y).card) :
    ∃ v, p * ∑ y, w y ≤ ∑ y, if v ∈ A y then w y else 0 := by
  have total : (∑ _v : Y, p * ∑ y, w y) ≤ ∑ v, ∑ y, if v ∈ A y then w y else 0 := by
      rw [sum_comm (s:=univ) (t:=univ) (f:=fun v y => if v ∈ A y then w y else 0),
        sum_const,card_univ,nsmul_eq_mul,←mul_assoc,mul_comm (Fintype.card Y : ℝ),mul_sum]
      apply sum_le_sum
      intro y _
      rw [←sum_filter]
      simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (many y) (nn y)
  obtain ⟨v,_,hit⟩ := exists_le_of_sum_le univ_nonempty total
  exact ⟨v,hit⟩

def decay (c p : ℝ) := p * (c/(1+c))

theorem greedyLabel [Nonempty Y] (cp : 0 ≤ c) (pp : 0 ≤ p)
    (w : Y → ℝ) (nn : ∀ y, 0 ≤ w y) (A : Y → Finset Y)
    (many : ∀ y, p * Fintype.card Y ≤ (A y).card) :
    ∃ v, (∑ y, if v ∈ A y then exp (-c) * w y else w y) ≤
      exp (-(decay c p)) * ∑ y, w y := by
  obtain ⟨v,hit⟩ := mostWeight w nn A many
  have ge : 0 ≤ 1 - exp (-c) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have loss : c/(1+c) ≤ 1 - exp (-c) := by
    have e : 1+c ≤ exp c := by rw [add_comm];exact add_one_le_exp _
    rw [exp_neg]
    have h := one_div_le_one_div_of_le (by positivity : 0 < 1+c) e
    simp only [one_div] at h
    have eq : c/(1+c) = 1 - (1+c)⁻¹ := by field_simp; ring
    rw [eq]
    linarith
  have mass : 0 ≤ ∑ y, w y := sum_nonneg fun y _ => nn y
  refine ⟨v,?_⟩
  calc
    _ = (∑ y, w y) - (1 - exp (-c)) * ∑ y, if v ∈ A y then w y else 0 := by
      rw [mul_sum,←sum_sub_distrib]
      apply sum_congr rfl
      intro y _
      split <;> ring
    _ ≤ (∑ y, w y) - c/(1+c) * (p * ∑ y, w y) :=
      sub_le_sub_left (mul_le_mul loss hit (mul_nonneg pp mass) ge) _
    _ = (-(decay c p)+1)*(∑ y, w y) := by unfold decay; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_one_le_exp _) mass

/-- A deficient row costs at least one. With q labels it costs zero. -/
def charge (c : ℝ) (q k : ℕ) :=
  if k < q then exp (c*(q:ℝ) - c*(k:ℝ)) else 0

theorem charge_nn (c : ℝ) (q k : ℕ) : 0 ≤ charge c q k := by
  unfold charge
  split <;> positivity

theorem charge_step (c : ℝ) (q k : ℕ) :
    charge c q (k+1) ≤ exp (-c) * charge c q k := by
  by_cases h : k+1 < q
  · rw [charge,ite_eq_left h,charge,ite_eq_left (by omega : k < q),←exp_add]
    apply le_of_eq
    congr 1
    push_cast
    ring
  · rw [charge,ite_eq_right h]
    exact mul_nonneg (exp_pos _).le (charge_nn _ _ _)

theorem charge_lower (cp : 0 ≤ c) {k : ℕ} (h : k < q) :
    1 ≤ charge c q k := by
  rw [charge,ite_eq_left h]
  exact one_le_exp_iff.mpr (sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    (by exact_mod_cast h.le) cp))

def priceRate (u : ℕ) : ℝ := 1/(4*(u:ℝ))
def avail (u M P : ℕ) : ℝ := ((4*(u:ℝ)-1)*M)/(4*(u:ℝ)*P)

theorem avail_le (up : 1 ≤ u) (pp : 0 < P) {b : ℕ}
    (ok : 4*u*M ≤ 4*u*b+M) : avail u M P * P ≤ b := by
  unfold avail
  have bo : (4:ℝ)*u*M ≤ 4*(u:ℝ)*b+M := by exact_mod_cast ok
  have pos : (0:ℝ) < u := by exact_mod_cast up
  have pos' : (0:ℝ) < P := by exact_mod_cast pp
  field_simp
  linarith

theorem avail_nn (up : 1 ≤ u) (M P : ℕ) : 0 ≤ avail u M P := by
  have h : (1:ℝ) ≤ u := by exact_mod_cast up
  have h' : (0:ℝ) ≤ 4*(u:ℝ)-1 := by linarith
  unfold avail
  positivity

theorem decay_bound (up : 1 ≤ u) (pp : 0 < P)
    (low : (u+1)*(q*P) ≤ u*(s*M)) :
    priceRate u*q + q/(20*(u:ℝ)^2) ≤ s * decay (priceRate u) (avail u M P) := by
  have u1 : (1:ℝ) ≤ u := by exact_mod_cast up
  have pos : (0:ℝ) < u := by linarith
  have pos' : (0:ℝ) < P := by exact_mod_cast pp
  have h : ((u:ℝ)+1)*(q*P:ℝ) ≤ (u:ℝ)*(s*M:ℝ) := by exact_mod_cast low
  have large : (1+1/(2*(u:ℝ)))*q ≤ s * avail u M P := by
    have g := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 4*(u:ℝ)-1 by linarith)
    unfold avail
    field_simp
    apply le_of_mul_le_mul_left _ pos
    linarith only [g,mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (u:ℝ)-1 by linarith)
      (Nat.cast_nonneg (α:=ℝ) q)) (Nat.cast_nonneg (α:=ℝ) P)]
  rw [decay,←mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right large (by unfold priceRate;positivity))
  unfold priceRate
  field_simp
  nlinarith only [mul_nonneg (show (0:ℝ) ≤ (u:ℝ)-1 by linarith) (Nat.cast_nonneg (α:=ℝ) q)]

end
end Astra.Hamming
