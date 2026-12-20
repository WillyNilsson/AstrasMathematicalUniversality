module

public import Astra.Repair

/-!
# A uniform finite bound

u is a free positive integer controlling the excess. The factor (n+r)^r
dominates r! times either the sphere or the ball volume.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

def accuracy (u r : ℕ) := u * (8*u*r)^r

variable {u r k n d t e g c v : ℕ}

theorem splitLength (up : 1 ≤ u) (rp : 1 ≤ r) {k₀ : ℕ} (big : 2*u*r + 2*k₀ ≤ n) :
    ∃ k d : ℕ, k₀ ≤ k ∧ k+r*2^d ≤ n ∧ u*(n+r) ≤ (u+2)*k ∧ n+r ≤ 8*u*r*2^d := by
  let x := n/(2*u*r)
  have dp : 0 < 2*u*r := by positivity
  have xp : 1 ≤ x := (Nat.le_div_iff_mul_le dp).mpr (by rw [one_mul];omega)
  let d := Nat.log 2 x
  obtain ⟨low,hi⟩ := dyadic x xp
  have small : 2*u*(r*2^d) ≤ n := by
    rw [←mul_assoc,mul_comm]
    exact (Nat.le_div_iff_mul_le dp).mp low
  have high : n < 4*u*r*2^d :=
    ((Nat.div_lt_iff_lt_mul dp).mp hi).trans_eq (by unfold d;ring)
  have le : 2*(r*2^d) ≤ n := (Nat.mul_le_mul_right _ (show 2 ≤ 2*u by omega)).trans small
  have rr : r ≤ r*2^d := Nat.le_mul_of_pos_right _ (by positivity)
  let k := n-r*2^d
  have fit : k + r*2^d = n := by unfold k;omega
  refine ⟨k,d,by omega,fit.le,?_,?_⟩
  · have aux : u*(r*2^d + r) ≤ n :=
      (Nat.mul_le_mul_left u (show r*2^d + r ≤ 2*(r*2^d) by omega)).trans
        ((by ring : u*(2*(r*2^d)) = 2*u*(r*2^d)).le.trans small)
    rw [←fit,add_assoc,mul_add,add_mul]
    omega
  · have eq : 8*u*r*2^d = 2*(4*u*r*2^d) := by ring
    omega

theorem combinedPrice
    (fit : u*(n+r) ≤ (u+2)*k) (reserve : n+r ≤ 8*u*r*v)
    (main : u^(r+1)*k^r*t ≤ (u+2)^(r+1)*r.factorial*g)
    (miss : accuracy u r * e ≤ 2*g) :
    u^(2*r+1)*(n+r)^r*(t*v^r+e) ≤ (u+4)^(2*r+1)*r.factorial*(g*v^r) := by
  have h₁ : u^(2*r+1)*(n+r)^r*(t*v^r) ≤ (u+2)^(2*r+1)*r.factorial*(g*v^r) := by
    calc
      _ = (u*(n+r))^r * (u^(r+1)*t*v^r) := by rw [mul_pow]; ring
      _ ≤ ((u+2)*k)^r * (u^(r+1)*t*v^r) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left fit _)
      _ = (u+2)^r * v^r * (u^(r+1)*k^r*t) := by rw [mul_pow];ring
      _ ≤ (u+2)^r * v^r * ((u+2)^(r+1)*r.factorial*g) := Nat.mul_le_mul_left _ main
      _ = _ := by ring
  have h₂ : u^(2*r+1)*(n+r)^r*e ≤ 2*(u+2)^(2*r)*r.factorial*(g*v^r) := by
    calc
      _ ≤ u^(2*r+1)*(8*u*r*v)^r*e :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left reserve _))
      _ = u^(2*r)*v^r*(accuracy u r * e) := by unfold accuracy;rw [mul_pow (8*u*r)];ring
      _ ≤ (u+2)^(2*r)*v^r*(2*g) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)) miss
      _ = 2*(u+2)^(2*r)*1*(g*v^r) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.factorial_pos r))
  rw [mul_add]
  apply (Nat.add_le_add h₁ h₂).trans
  calc
    _ = (u+4)*(u+2)^(2*r)*r.factorial*(g*v^r) := by ring
    _ ≤ (u+4)*(u+4)^(2*r)*r.factorial*(g*v^r) := by gcongr;omega
    _ = _ := by rw [pow_succ']

theorem finiteCover (pr : Primary r u (accuracy u r) k)
    (len : k+r*2^d ≤ n) (fit : u*(n+r) ≤ (u+2)*k) (reserve : n+r ≤ 8*u*r*2^d) :
    ∃ C : Finset (Word n), Exact r C ∧
      u^(2*r+1)*(n+r)^r*C.card ≤ (u+4)^(2*r+1)*r.factorial*2^n := by
  obtain ⟨I,G,fi,ag,fg,modu,col,T,E,ki,gen,main,miss⟩ := pr
  obtain ⟨C,cov,p⟩ := repairedCover gen ((Nat.add_le_add_right ki _).trans len)
  have total := combinedPrice fit reserve main miss
  refine ⟨C,cov,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Fintype.card G*(2^d)^r by
    have := Fintype.card_pos (α:=G); positivity)
  calc
    _ = u^(2*r+1)*(n+r)^r*(C.card*(Fintype.card G*(2^d)^r)) := by ring
    _ ≤ u^(2*r+1)*(n+r)^r*(2^n*(T.card*(2^d)^r+E.card)) := Nat.mul_le_mul_left _ p
    _ = 2^n * (u^(2*r+1)*(n+r)^r*(T.card*(2^d)^r+E.card)) := by ring
    _ ≤ 2^n * ((u+4)^(2*r+1)*r.factorial*(Fintype.card G*(2^d)^r)) :=
      Nat.mul_le_mul_left _ total
    _ = _ := by ring

def threshold (r u : ℕ) :=
  let a := accuracy u r
  2*u*r + 2*cutoff r u a (fieldOrder r u a)

/-- A natural-number certificate uniform over all sufficiently large n. -/
theorem explicitBound (rp : 1 ≤ r) (up : 1 ≤ u) :
    ∀ n ≥ threshold r u, ∃ C : Finset (Word n), Exact r C ∧
      u^(2*r+1)*(n+r)^r*C.card ≤ (u+4)^(2*r+1)*r.factorial*2^n := by
  have ua : u ≤ accuracy u r := Nat.le_mul_of_pos_right _ (by positivity)
  have ok := primary r up ua
  intro n hn
  unfold threshold at hn
  obtain ⟨k,d,kl,len,fit,res⟩ := splitLength up rp hn
  exact finiteCover (ok k kl) len fit res

theorem uniformBound (rp : 1 ≤ r) (up : 1 ≤ u) :
    ∃ N, ∀ n ≥ N, ∃ C : Finset (Word n), Exact r C ∧
      u^(2*r+1)*(n+r)^r*C.card ≤ (u+4)^(2*r+1)*r.factorial*2^n :=
  ⟨threshold r u,explicitBound rp up⟩

end
end Astra.Hamming
