module

public import Astra.FineBand

/-!
# Rational upper and lower error tolerances for the interval sieve

The two lists are certificates for linear inequalities. We check all
inequalities by integer arithmetic through index 48. Thereafter all
three arguments in each recurrence lie on the same geometric tail.
The process used to find the lists is not a premise of the proof.
-/
@[expose] public section

namespace Astra.Alphabet.Fine
open Finset
open scoped Classical
noncomputable section

variable {i k : ℕ}

def lowTable : Array ℕ := #[
  100000000,100000000,100000000,100000000,100000000,100000000,100000000,
  100000000,100000000,100000000,100000000,100000000,100000000,100000000,
  100000000,100000000,100000000,100000000,100000000,97044348,79990118,
  66155843,54839479,45520134,37804031,31388671,26038403,21567390,17827468,
  14699362,12086203,9908699,8101474,6610273,5389799,4402023,3614856,
  2997980,2511843,2126659,1819812]

def highTable : Array ℕ := #[
  100000000,100000000,3243393336,1551636308,994484327,717579792,552101642,
  442113832,363739661,305076594,259527981,223143749,193414524,168669900,
  147754981,129845835,114338903,100781967,88829535,78213119,68720925,
  60183647,52464320,45450962,39051119,33187797,27796355,22822128,18329355,
  14775808,11951572,9698488,7895867,6450608,5290203,4357716,3608110,
  3005532,2521280,2132259,1819812]

def entry (a : Array ℕ) (i : ℕ) := a[cap i]?.getD 0

def amount (a : Array ℕ) (i : ℕ) : ℝ :=
  (entry a i:ℝ) * (25/29:ℝ)^(i-40) / 100000000

def lower := amount lowTable
def upper := amount highTable

def fixed (a : Array ℕ) (i : ℕ) : ℕ := entry a i * 25^(i-40) * 29^(9-(i-40))

theorem fixed_eq (a : Array ℕ) (le : i ≤ 49) :
    (fixed a i:ℝ) = (100000000*29^9)*amount a i := by
  have eq : (29:ℝ)^9 = 29^(9-(i-40)) * 29^(i-40) := by
    rw [←pow_add,Nat.sub_add_cancel (by omega)]
  unfold fixed amount
  push_cast
  rw [div_pow,eq]
  field_simp

theorem decay (a : Array ℕ) (high : 40 ≤ i) :
    amount a (i+1) = amount a i * (25/29) := by
  have e : cap (i+1)=cap i := by unfold cap;omega
  unfold amount entry
  rw [e,show i+1-40=i-40+1 by omega,pow_succ]
  ring

theorem limits (i : ℕ) :
    0 ≤ lower i ∧ lower i ≤ 99 ∧ 0 ≤ upper i ∧ upper i ≤ 99 := by
  have small : ∀ j : Fin 41, entry lowTable j.val ≤ 9900000000 ∧
      entry highTable j.val ≤ 9900000000 := by decide +kernel
  have h := small ⟨cap i,by unfold cap;omega⟩
  have e : cap (cap i)=cap i := by unfold cap;omega
  simp only [entry,e] at h
  have one (a : Array ℕ) (le : entry a i ≤ 9900000000) :
      0 ≤ amount a i ∧ amount a i ≤ 99 := by
    have m : (entry a i:ℝ) ≤ 9900000000 := by exact_mod_cast le
    unfold amount
    refine ⟨by positivity,?_⟩
    have h' := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) (entry a i))
      (show (25/29:ℝ)^(i-40) ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num))
    linarith only [m,h']
  exact ⟨(one _ h.1).1,(one _ h.1).2,one _ h.2⟩

theorem initial (h : i < 19) : lower i = 1 := by
  have eq : ∀ x : Fin 19, entry lowTable x.val = 100000000 := by decide +kernel
  unfold lower amount
  rw [show entry lowTable i = 100000000 from eq ⟨i,h⟩,show i-40=0 by omega]
  norm_num

theorem target : lower 19 ≤ 99/100 := by
  unfold lower amount
  rw [show entry lowTable 19=97044348 by decide +kernel]
  norm_num

def check (a b : Array ℕ) (i : ℕ) :=
  100*cap i*fixed a (i+1)+101*(fixed a i+fixed b (i-8)) ≤ 100*cap i*fixed a i

instance (a b : Array ℕ) (i : ℕ) : Decidable (check a b i) := by unfold check;infer_instance

theorem recurrence (a b : Array ℕ) (lo : k ≤ 48)
    (test : ∀ t : Fin 49, k ≤ t.val → check a b t.val) (ik : k ≤ i) :
    100*(cap i:ℝ)*amount a (i+1)+101*(amount a i+amount b (i-8)) ≤
      100*(cap i:ℝ)*amount a i := by
  induction i,ik using Nat.le_induction with
  | base =>
    have h := test ⟨k,by omega⟩ le_rfl
    change 100*cap k*fixed a (k+1)+101*(fixed a k+fixed b (k-8)) ≤ 100*cap k*fixed a k at h
    have u : 100*(cap k:ℝ)*fixed a (k+1)+101*((fixed a k:ℝ)+fixed b (k-8)) ≤
        100*(cap k:ℝ)*fixed a k := by exact_mod_cast h
    rw [fixed_eq _ (by omega),fixed_eq _ (by omega),fixed_eq _ (by omega)] at u
    linarith only [u]
  | succ i hi ih =>
    by_cases small : i+1 ≤ 48
    · have h := test ⟨i+1,by omega⟩ (Nat.le_succ_of_le hi)
      let j := i+1
      change 100*cap j*fixed a (j+1)+101*(fixed a j+fixed b (j-8)) ≤ 100*cap j*fixed a j at h
      have u : 100*(cap j:ℝ)*fixed a (j+1)+101*((fixed a j:ℝ)+fixed b (j-8)) ≤
          100*(cap j:ℝ)*fixed a j := by exact_mod_cast h
      rw [fixed_eq _ (by omega),fixed_eq _ (by omega),fixed_eq _ (by omega)] at u
      change 100*(cap j:ℝ)*amount a (j+1)+101*(amount a j+amount b (j-8)) ≤
        100*(cap j:ℝ)*amount a j
      linarith only [u]
    · have e : cap (i+1)=cap i := by unfold cap;omega
      rw [e,show i+1-8=i-8+1 by omega,decay a (show 40 ≤ i+1 by omega),
        decay b (show 40 ≤ i-8 by omega)]
      have x := decay a (show 40 ≤ i by omega)
      rw [x] at ih ⊢
      linarith only [ih]

theorem upper_rec (start : 2 ≤ i) :
    100*(cap i:ℝ)*upper (i+1)+101*(upper i+lower (i-8)) ≤ 100*(cap i:ℝ)*upper i :=
  recurrence highTable lowTable (by decide : 2 ≤ 48) (by decide +kernel) start

theorem lower_rec (start : 19 ≤ i) :
    100*(cap i:ℝ)*lower (i+1)+101*(lower i+upper (i-8)) ≤ 100*(cap i:ℝ)*lower i :=
  recurrence lowTable highTable (by decide : 19 ≤ 48) (by decide +kernel) start

end
end Astra.Alphabet.Fine
