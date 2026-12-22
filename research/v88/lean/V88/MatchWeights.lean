import V88.BalancedRows

/-! Simultaneous exact matching of absolute sums and squared lengths.
The first vector generates the unit ideal over every commutative ring.
The second is a fixed vector multiplied by the chosen denominator. -/
namespace V88.Match
open Finset

abbrev Slot := Fin 6 × Bool

def pair (n : ℕ) (u : Fin 6 → ℕ) (i : Slot) : ℕ :=
  if i.2 then n + u i.1 else n - u i.1

theorem pair_sum {n : ℕ} {u : Fin 6 → ℕ} (le : ∀ i, u i ≤ n) :
    ∑ i, pair n u i = 12*n := by
  rw [Fintype.sum_prod_type]
  have h (i : Fin 6) : ∑ b, pair n u (i,b) = 2*n := by
    simp [pair,le]
    have := le i
    omega
  simp_rw [h]
  simp
  omega

theorem pair_sq {n : ℕ} {u : Fin 6 → ℕ} (le : ∀ i, u i ≤ n)
    (hu : ∑ i, u i ^ 2 = n^2) :
    ∑ i, pair n u i ^ 2 = 14*n^2 := by
  rw [Fintype.sum_prod_type]
  have h (i : Fin 6) : ∑ b, pair n u (i,b) ^ 2 = 2*n^2+2*u i^2 := by
    simp only [Fintype.sum_bool,pair,ite_true,Bool.false_eq_true,ite_false]
    have e := Nat.sub_add_cancel (le i)
    nlinarith
  simp_rw [h]
  rw [sum_add_distrib,← mul_sum,← mul_sum,hu]
  simp
  ring

theorem pair_cube {n : ℕ} {u : Fin 6 → ℕ} (le : ∀ i, u i ≤ n)
    (hu : ∑ i, u i ^ 2 = n^2) :
    ∑ i, pair n u i ^ 3 = 18*n^3 := by
  rw [Fintype.sum_prod_type]
  have h (i : Fin 6) : ∑ b, pair n u (i,b) ^ 3 = 2*n^3+6*n*u i^2 := by
    simp only [Fintype.sum_bool,pair,ite_true,Bool.false_eq_true,ite_false]
    have e := Nat.sub_add_cancel (le i)
    generalize n - u i = t at *
    rw [← e]
    ring
  simp_rw [h]
  rw [sum_add_distrib,← mul_sum,← mul_sum,hu]
  simp
  ring

structure Weights (n : ℕ) where
  a : Slot → ℕ
  unit : a (0,true) = n
  next : a (1,true) = n+1
  mass : ∑ i, a i = 12*n
  energy : ∑ i, a i ^ 2 = 14*n^2
  third : ∑ i, a i ^ 3 = 18*n^3

theorem exists_weights {n : ℕ} (pos : 0 < n) : Nonempty (Weights n) := by
  obtain ⟨c,one,sq⟩ := Records.coefficients pos
  let u : Fin 6 → ℕ := Fin.cons 0 c
  have hu : ∑ i, u i ^ 2 = n^2 := by
    rw [Fin.sum_univ_succ]
    simpa [u] using sq
  have le (i : Fin 6) : u i ≤ n := by
    have e := single_le_sum (f := fun j => u j ^ 2) (s := univ)
      (fun j _ => Nat.zero_le _) (mem_univ i)
    rw [hu] at e
    nlinarith
  refine ⟨⟨pair n u,?_,?_,pair_sum le,pair_sq le hu,pair_cube le hu⟩⟩
  · simp [pair,u]
  · change n + c 0 = n+1
    rw [one]

end V88.Match
