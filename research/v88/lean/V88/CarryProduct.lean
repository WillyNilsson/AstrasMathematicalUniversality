import V88.CarryDigit
import V88.CarryMoments

/-! A generating polynomial for all pairs simultaneously. The coefficient
at P-1 tests membership. The coefficient at 2P-1 reads the carry. -/
namespace V88.Carry
open Polynomial Finset
noncomputable section

abbrev Pair (p : ℕ) := ZMod p × ZMod p

variable {p : ℕ} [hp : Fact p.Prime] {I : Type} [Fintype I]

def score (x : Pair p) := x.1.val*x.2.val

def wt (a b : ℕ) (x : Pair p) := x.1^a*x.2^b

def onePair (p : ℕ) [Fact p.Prime] (a b : ℕ) : (ZMod p)[X] :=
  ∑ x : Pair p, C (wt a b x) * (X+1)^score x

theorem single_coeff (a b k : ℕ) :
    (onePair p a b).coeff k = moment p a b k := by
  simp only [onePair, finsetSum_coeff, coeff_C_mul, coeff_X_add_one_pow, Fintype.sum_prod_type,
    score,wt,moment]

def startAt (p a b : ℕ) := p-1-min a b

theorem initial (a b : ℕ) : (X : (ZMod p)[X])^startAt p a b ∣ onePair p a b := by
  apply X_pow_dvd_iff.mpr
  intro d hd
  rw [single_coeff]
  exact vanishes _ _ _ (by unfold startAt at hd; omega)

def code (x : I → Pair p) := ∑ i,score (x i)
def mon (a b : I → ℕ) (x : I → Pair p) := ∏ i, wt (a i) (b i) (x i)
def poly (p s : ℕ) [Fact p.Prime] (a b : I → ℕ) : (ZMod p)[X] :=
  (∏ i, onePair p (a i) (b i)) * (X+1)^(p^s-1)

theorem expanded [DecidableEq I] (s : ℕ) (a b : I → ℕ) :
    poly p s a b = ∑ x : I → Pair p, C (mon a b x) * (X+1)^(code x+(p^s-1)) := by
  classical
  unfold poly onePair
  rw [Fintype.prod_sum (κ := fun _ : I => Pair p)
    (fun i x => C (wt (a i) (b i) x) * (X + 1)^score x),sum_mul]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib,← _root_.map_prod,prod_pow_eq_pow_sum, mul_assoc,← pow_add]
  rfl

theorem measure [DecidableEq I] (s t : ℕ) (a b : I → ℕ) :
    (poly p s a b).coeff (p^s*t+(p^s-1)) =
      ∑ x : I → Pair p, if p^s ∣ code x then
        mon a b x * ((code x / p^s).choose t : ZMod p) else 0 := by
  rw [expanded,finsetSum_coeff]
  apply sum_congr rfl
  intro x _
  rw [coeff_C_mul,coeff_X_add_one_pow,selected]
  split <;> simp

theorem below (s : ℕ) (a b : I → ℕ) (j : ℕ)
    (h : j < ∑ i,startAt p (a i) (b i)) : (poly p s a b).coeff j = 0 := by
  refine X_pow_dvd_iff.mp ?_ j h
  unfold poly
  apply dvd_mul_of_dvd_left
  rw [← prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ (fun i _ => initial _ _)

theorem diagonal (s : ℕ) (a : I → ℕ) (h : ∀ i, a i ≤ p-1) :
    (poly p s a a).coeff (∑ i,startAt p (a i) (a i)) ≠ 0 := by
  choose f hf using fun i => initial (p:=p) (a i) (a i)
  have he (i : I) : (f i).coeff 0 ≠ 0 := by
    have hu := h i
    have hl := leading (p:=p) (a i) (startAt p (a i) (a i)) (by simp [startAt]; omega)
    rw [← single_coeff,hf,coeff_X_pow_mul',ite_eq_left (le_refl _), Nat.sub_self] at hl
    exact hl
  simp_rw [poly, hf]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, mul_assoc, coeff_X_pow_mul',
      ite_eq_left (le_refl _), Nat.sub_self, ← constantCoeff_apply, _root_.map_mul, _root_.map_pow,
      _root_.map_prod]
  simp only [constantCoeff_apply,coeff_add,coeff_X_zero,coeff_one,ite_true,zero_add,one_pow,mul_one]
  exact prod_ne_zero_iff.mpr (fun i _ => he i)

end
end V88.Carry
