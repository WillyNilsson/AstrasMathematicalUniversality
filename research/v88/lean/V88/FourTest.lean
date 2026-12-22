import V88.SixCriterion
import V88.OneArray

/-! No distinguished primes enter the fixed-size rank test.
Both sides are read directly from the three integer matrices. -/
namespace V88.SixPoint
open Real Finset Grouping
noncomputable section

def atPrime (M : Mat ℤ) (p : ℕ) :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    (M.map (Int.castRingHom (ZMod p))).rank
  else 4

def drops (M : Mat ℤ) :=
  ∑ p ∈ M.det.natAbs.primeFactors, ht p * (log (4/(atPrime M p : ℝ))/log 4)

def reading (a b : ℕ) := regroup (a:ℤ) (b:ℤ)

def measured (a b : ℕ) :=
  drops (reading a b first) + drops (reading a b second) + drops (reading a b third)

def Test (q : ℝ) :=
  ∃ C : ℝ, ∀ a b : ℕ, 0 < a → a < b → a.Coprime b →
    ht (reading a b third).det.natAbs/4 ≤ C + q*measured a b

theorem reduction (a b : ℕ) (g : Grouping) (p : ℕ) :
    (reading a b g).map (Int.castRingHom (ZMod p)) =
      regroup (a:ZMod p) (b:ZMod p) g := by
  ext i j
  cases g <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.map_apply,reading,regroup,entry,hiBit,loBit]

theorem factors {a b : ℕ} (ha : 0 < a) (lt : a < b) (co : a.Coprime b)
    (g : Grouping) :
    (reading a b g).det.natAbs.primeFactors =
      (mark a b g * extra a b g).primeFactors := by
  have hm : 0 < mark a b g := by cases g <;> simp only [mark] <;> omega
  have hs : 0 < extra a b g := by cases g <;> simp only [extra] <;> omega
  rw [reading,actual_det co lt.le g,smith_det,Int.natAbs_mul,Int.natAbs_pow,
    Int.natAbs_natCast,Int.natAbs_natCast,Nat.primeFactors_mul (by positivity) hs.ne',
    Nat.primeFactors_pow _ (by decide),Nat.primeFactors_mul hm.ne' hs.ne']

theorem drops_eq {a b : ℕ} (ha : 0 < a) (lt : a < b) (co : a.Coprime b)
    (g : Grouping) : drops (reading a b g) = cut (mark a b g) (extra a b g) := by
  rw [drops,factors ha lt co,cut]
  apply sum_congr rfl
  intro p hp
  have h := (Nat.mem_primeFactors.mp hp).1
  let _ : Fact p.Prime := ⟨h⟩
  have e : atPrime (reading a b g) p = residue (mark a b g) (extra a b g) p := by
    rw [atPrime,residue,dite_eq_left h,dite_eq_left h,reduction]
    exact actual_rank co lt.le g
  rw [e]

theorem measured_eq {a b : ℕ} (ha : 0 < a) (lt : a < b) (co : a.Coprime b) :
    measured a b = total a b := by
  unfold measured
  simp only [drops_eq ha lt co,mark,extra,total]

theorem test_iff (q : ℝ) : Test q ↔ Comparison focus q := by
  unfold Test Comparison
  apply exists_congr
  intro C
  apply forall_congr' ; intro a
  apply forall_congr' ; intro b
  apply forall_congr' ; intro ha
  apply forall_congr' ; intro lt
  apply forall_congr' ; intro co
  rw [measured_eq ha lt co,reading,actual_det co lt.le]
  rfl

theorem fixed_size : (∀ q : ℝ, cutoff < q → Test q) ↔ Standard := by
  simp_rw [test_iff]
  exact third_iff

theorem test_sharp (h : Standard) {q : ℝ} (hq : 0 < q) :
    Test q ↔ cutoff < q := (test_iff q).trans (sharp h hq)

theorem test_fails {q : ℝ} (hq : 0 < q) (e : q ≤ cutoff) : ¬ Test q := by
  rw [test_iff,compare_iff _ hq]
  have hc := one_div_le_one_div_of_le hq e
  rw [cutoff,one_div_one_div] at hc
  exact no_larger hc

end
end V88.SixPoint
