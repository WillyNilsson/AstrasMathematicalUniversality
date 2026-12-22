import V88.PriceFactors
import V88.PricePolynomial

/-! A one-number measurement with explicit error and coefficient
denominator bounds. The index m is the local multiplicity. -/
namespace V88.Padding
open Polynomial Finset Real
noncomputable section

def clears (s : Multiset ℝ) (d : ℕ) :=
  ∀ i, ∃ a : ℤ, (record s).coeff i * d = a

theorem clear_cons (s : Multiset ℝ) {d e : ℕ} {a : ℝ}
    (h : clears s d) (z : ℤ) (eq : a * e = z) : clears (a ::ₘ s) (d*e) := by
  intro i
  cases i with
  | zero =>
    refine ⟨(d:ℤ)*e,?_⟩
    rw [coeff_constant,one_mul]
    push_cast
    rfl
  | succ i =>
    obtain ⟨p,hp⟩ := h (i+1)
    obtain ⟨q,hq⟩ := h i
    refine ⟨p*e-z*q,?_⟩
    rw [coeff_next]
    push_cast
    rw [← hp,← hq,← eq]
    ring

variable {ι : Type*}

def entries (I : Finset ι) (m : ι → ℕ) (R : ℝ) (x : ι → ℝ) :=
  ∑ i ∈ I, Multiset.replicate (m i) (R-x i)

theorem recorded (I : Finset ι) (m : ι → ℕ) (R : ℝ) (x : ι → ℝ) (u : ℝ) :
    (record (entries I m R x)).eval u = polynomial I m R x u := by
  classical
  have he (s t : Multiset ℝ) : record (s+t) = record s * record t := by
    simp [record]
  induction I using Finset.induction_on with
  | empty => simp [entries,record,polynomial]
  | @insert a s ne h =>
    simp only [entries, polynomial] at *
    rw [sum_insert ne,he,eval_mul,prod_insert ne,h]
    simp [record,Multiset.map_replicate,Multiset.prod_replicate,factor]

theorem total_read (I : Finset ι) (m : ι → ℕ) (D g R Q : ℝ) (x : ι → ℝ)
    (degree : 0 < D) (sep : 0 < g) (rank : R ≤ Q) (pos : 0 < Q)
    (data : ∀ i ∈ I, 0 < x i) :
    exp (-(D/g)*loss I m D g R Q x) =
      (record (entries I m R x)).eval (1/Q) := by
  rw [recorded,response I m D g R Q x degree sep rank pos data]

structure Eligible (s : Multiset ℝ) (R L : ℝ) (N : ℕ) : Prop where
  active : 0 ∉ s
  cap : ∀ a ∈ s, |a| ≤ R
  places : s.card ≤ N
  denom : ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ L ∧ clears s d

theorem certified {s : Multiset ℝ} {R L : ℝ} {N : ℕ} (h : Eligible s R L N)
    (pos : 0 ≤ R) (i : ℕ) :
    |(record s).coeff i| ≤ (1+R)^N ∧ grid L ((record s).coeff i) := by
  obtain ⟨d,p,b,hc⟩ := h.denom
  obtain ⟨a,ha⟩ := hc i
  exact ⟨(coeff_size pos s h.cap i).trans (pow_le_pow_right₀ (by linarith) h.places),
    d,a,p,b,ha⟩

theorem unique_record {s t : Multiset ℝ} {R L Q z : ℝ} {N : ℕ} (pos : 0 ≤ R)
    (hs : Eligible s R L N) (ht : Eligible t R L N)
    (big : 2 ≤ Q) (room : 8*(1+R)^N ≤ (1/L^2)*Q)
    (u : 4*Q^(N+1)*|(record s).eval (1/Q)-z| < 1/L^2)
    (v : 4*Q^(N+1)*|(record t).eval (1/Q)-z| < 1/L^2) :
    s=t := by
  apply factors_unique hs.active ht.active
  exact one_reading big (by positivity) room (record s) (record t)
    ((degree_bound s).trans_lt (Nat.lt_succ_of_le hs.places))
    ((degree_bound t).trans_lt (Nat.lt_succ_of_le ht.places))
    (certified hs pos) (certified ht pos) u v

end
end V88.Padding
