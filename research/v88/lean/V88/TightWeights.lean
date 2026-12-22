import V88.TightIdentity

/-! A common presentation for any family of row subsets. Each subset
uses indivisible weights only on its own original rows. -/
namespace V88.Tight
open Finset Match

variable {A V I S : Type} [Fintype A] [AddCommGroup V] {n : ℕ}
  (v : Weights n) (w : Weights 1) (a : A → V) (z : I → A → ℤ)

def weight (b : Bool) : Part A → Slot → ℕ :=
  Sum.elim (fun _ => if b then v.a else back w n) (fun _ => back w n)

def augmented (c : I → Bool) (x : I × Part A × Slot) : V :=
  weight v w (c x.1) x.2.1 x.2.2 • block a (z x.1) x.2.1

omit [Fintype A] in
theorem mass (b : Bool) (p : Part A) {r : ℕ} (hr : r = 1 ∨ r = 2 ∨ r = 3) :
    (∑ i, weight v w b p i ^ r) = ∑ i, v.a i ^ r := by
  cases p <;> cases b <;> first | rfl | exact (Match.equal v w hr).symm

variable [Fintype I]

theorem observe [CommSemiring S] (c : I → Bool) (f : V → S) {r : ℕ}
    (hr : r = 1 ∨ r = 2 ∨ r = 3)
    (hf : ∀ (m : ℕ) (x : V), f (m • x) = (m:S)^r*f x) :
    (∑ j, f (augmented v w a z c j)) =
      (↑(∑ k, v.a k ^ r):S) * ∑ i, ∑ p, f (block a (z i) p) := by
  rw [Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro p _
  simp only [augmented,hf,← sum_mul]
  rw [← mass v w (c i) p hr]
  simp only [Nat.cast_sum,Nat.cast_pow]

theorem gram [CommRing S] (c : I → Bool) (L M : V →+ S) :
    (∑ j, L (augmented v w a z c j) * M (augmented v w a z c j)) =
      28 * (n:S)^2 * (∑ i, ∑ k, (z i k:S)^2) * ∑ k, L (a k) * M (a k) := by
  have hf (m : ℕ) (x : V) :
      L (m • x) * M (m • x) = (m:S)^2 * (L x * M x) := by
    simp only [map_nsmul,nsmul_eq_mul]
    ring
  rw [observe v w a z c (fun x => L x*M x) (r := 2) (Or.inr (Or.inl rfl)) hf]
  simp_rw [identity a _ L M,v.energy]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← sum_mul,← mul_sum]
  ring

end V88.Tight
