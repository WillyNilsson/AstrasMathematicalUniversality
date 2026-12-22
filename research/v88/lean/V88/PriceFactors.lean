import V88.PricePrecision

/-! Recovery of the finite multiset, including all multiplicities.
The value zero contributes a factor one and is excluded explicitly. -/
namespace V88.Padding
open Polynomial
noncomputable section

def factor (a : ℝ) : ℝ[X] := 1 - C a * X
def record (s : Multiset ℝ) : ℝ[X] := (s.map factor).prod

theorem fact_ne (a : ℝ) : factor a ≠ 0 := by
  intro h
  have t := congrArg (eval 0) h
  simp [factor] at t

theorem at_point {a : ℝ} (ha : a ≠ 0) (s : Multiset ℝ) :
    (record s).eval (1/a) = 0 ↔ a ∈ s := by
  rw [record,eval_multiset_prod,Multiset.map_map,Multiset.prod_eq_zero_iff,Multiset.mem_map]
  simp only [Function.comp_apply,factor,eval_sub,eval_one,eval_mul,eval_C,eval_X]
  constructor
  · rintro ⟨x,hx,e⟩
    rw [← div_eq_mul_one_div,sub_eq_zero] at e
    have := (div_eq_iff ha).mp e.symm
    rw [one_mul] at this
    exact this ▸ hx
  intro h
  exact ⟨a,h,by field_simp; ring⟩

theorem cons_record (a : ℝ) (s : Multiset ℝ) :
    record (a ::ₘ s) = factor a * record s := by
  simp [record]

theorem factors_unique {s t : Multiset ℝ} (hs : 0 ∉ s) (ht : 0 ∉ t)
    (e : record s = record t) : s=t := by
  induction s using Multiset.induction_on generalizing t with
  | empty =>
    by_contra n
    obtain ⟨a,ma⟩ := Multiset.exists_mem_of_ne_zero (Ne.symm n)
    have ha : a ≠ 0 := by rintro rfl; exact ht ma
    have u := (at_point ha t).mpr ma
    rw [← e] at u
    simp [record] at u
  | cons a s ih =>
    have ha : a ≠ 0 := by rintro rfl; exact hs (by simp)
    have u := (at_point ha (a ::ₘ s)).mpr (by simp)
    rw [e,at_point ha] at u
    obtain ⟨q,rfl⟩ := Multiset.exists_cons_of_mem u
    rw [cons_record,cons_record] at e
    have he := ih (fun h => hs (Multiset.mem_cons_of_mem h))
      (t := q) (fun h => ht (Multiset.mem_cons_of_mem h)) (mul_left_cancel₀ (fact_ne a) e)
    rw [he]

theorem degree_bound (s : Multiset ℝ) : (record s).natDegree ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [record]
  | cons a s h =>
    have k : (factor a).natDegree ≤ 1 := by
      apply (natDegree_sub_le _ _).trans
      have u := natDegree_mul_le (p := C a) (q := (X:ℝ[X]))
      simp only [natDegree_C,natDegree_X,zero_add] at u
      exact max_le (by simp) u
    rw [cons_record,Multiset.card_cons]
    exact natDegree_mul_le.trans (by omega)

theorem coeff_next (a : ℝ) (s : Multiset ℝ) (i : ℕ) :
    (record (a ::ₘ s)).coeff (i+1) =
      (record s).coeff (i+1)-a*(record s).coeff i := by
  rw [cons_record,factor,sub_mul,one_mul,mul_assoc,coeff_sub,coeff_C_mul,coeff_X_mul]

theorem coeff_constant (s : Multiset ℝ) : (record s).coeff 0 = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [record]
  | cons a s h =>
    rw [cons_record,factor,sub_mul,one_mul,mul_assoc,coeff_sub,coeff_C_mul,coeff_X_mul_zero,h]
    ring

theorem coeff_size {R : ℝ} (hr : 0 ≤ R) (s : Multiset ℝ)
    (bound : ∀ a ∈ s, |a| ≤ R) (i : ℕ) :
    |(record s).coeff i| ≤ (1+R)^s.card := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    rw [show record 0 = 1 by simp [record],coeff_one]
    split <;> simp
  | cons a s h =>
    have u := h (fun x hx => bound x (Multiset.mem_cons_of_mem hx))
    cases i with
    | zero =>
      rw [coeff_constant,abs_one]
      exact one_le_pow₀ (by linarith)
    | succ i =>
      rw [coeff_next,Multiset.card_cons,pow_succ]
      apply le_trans (abs_sub _ _)
      rw [abs_mul]
      have k := mul_le_mul (bound a (by simp)) (u i) (abs_nonneg _) hr
      linarith [u (i+1)]

end
end V88.Padding
