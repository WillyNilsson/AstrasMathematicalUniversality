import V88.SameBits

/-! Extract an entire fiber of a many-to-one exponent map; all
coefficients are signed and the common bound applies before grouping. -/
namespace V88.Repeat
open Finset
noncomputable section

theorem fiber {I : Type} [Fintype I] (w : I → ℕ) {b : ℤ} (pos : 0 < b)
    (a : I → ℤ) (small : ∑ i, |a i| < b) (eq : ∑ i, b^(w i)*a i = 0) (t : ℕ) :
    ∑ i ∈ univ.filter (fun i => w i = t), a i = 0 := by
  let n := max t (univ.sup w) + 1
  let e (i : I) : Fin n :=
    ⟨w i,Nat.lt_succ_of_le ((le_sup (mem_univ i)).trans (le_max_right _ _))⟩
  let f (j : Fin n) := ∑ i, if e i = j then a i else 0
  have sm (j : Fin n) : |f j| < b := by
    refine lt_of_le_of_lt (abs_sum_le_sum_abs ..) (lt_of_le_of_lt (sum_le_sum ?_) small)
    intro i _
    by_cases h : e i = j <;> simp [h]
  have zero : ∑ j : Fin n, b^j.val*f j = 0 := by
    simp only [f,mul_sum]
    rw [sum_comm]
    simpa [mul_ite,e] using eq
  have h := Ascent.digits_zero pos n f sm zero
    ⟨t,Nat.lt_succ_of_le (le_max_left _ _)⟩
  simpa only [f,e,Fin.mk.injEq,sum_filter] using h

abbrev Choice (n : ℕ) := Fin n → Fin n
def power {n : ℕ} (a : Choice n) := ∑ i, 2^(a i).val
def choices (n : ℕ) := univ.filter (fun a : Choice n => power a = 2^n-1)

theorem bijective {n : ℕ} {a : Choice n} (mem : a ∈ choices n) :
    Function.Bijective a := by
  have e : power a = 2^n-1 := (mem_filter.mp mem).2
  have h : power a + 1 = 2^n := by have := Nat.two_pow_pos n; omega
  have t := (digits (n := n) (fun i => (a i).val) univ h).2 (by simp)
  exact Finite.injective_iff_bijective.mp fun i j he =>
    t (mem_univ i) (mem_univ j) (congrArg Fin.val he)

theorem identity (n : ℕ) : id ∈ choices n := by
  have e := ones n
  rw [← Fin.sum_univ_eq_sum_range] at e
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  unfold power
  simpa using Nat.eq_sub_of_add_eq e

end
end V88.Repeat
