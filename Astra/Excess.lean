module

public import Astra.Neighborhood

/-!
# Congruence obstructions to very small covering excess

The ordinary closed-neighborhood inequality is the van Wee bound. For
exact distance use open neighborhoods and round the coefficient of the
preceding sphere. The second correction vanishes in a useful residue class.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {n r t e d k : ℕ} {C : Finset (Word n)}

theorem roundMultiple (h : n ≤ k) (lt : t < d) (dn : d ∣ n+t) (dk : d ∣ k) :
    n+t ≤ k := by
  by_contra! h'
  have dd : d ∣ n+t-k := Nat.dvd_sub dn dk
  have large := Nat.le_of_dvd (by omega : 0 < n+t-k) dd
  omega

def pointHit (p : ℕ → Prop) (x y : Word n) : ℕ := if p (hammingDist x y) then 1 else 0

theorem pointTotal {p : ℕ → Prop} {V : ℕ}
    (cap : ∀ y : Word n, (univ.filter fun x => p (hammingDist x y)).card ≤ V) :
    (∑ x, ∑ y ∈ C, pointHit p x y) ≤ C.card*V := by
  rw [sum_comm]
  apply le_trans _ (show (∑ _y ∈ C, V) ≤ C.card*V by simp)
  apply sum_le_sum
  intro y _
  unfold pointHit
  rw [←card_filter]
  exact cap y

theorem pointLocal {p : ℕ → Prop} (cov : ∀ x, ∃ y ∈ C, p (hammingDist x y)) (x : Word n) :
    1 ≤ ∑ y ∈ C, pointHit p x y := by
  obtain ⟨y,hy,hd⟩ := cov x
  have h : pointHit p x y = 1 := by unfold pointHit;rw [ite_eq_left hd]
  exact h.ge.trans (single_le_sum (f:=pointHit p x) (fun _ _ => Nat.zero_le _) hy)

theorem exactHitDiv (x y : Word n) (rp : 1 ≤ r) (dn : r+1 ∣ n-(r-1)+e) :
    r+1 ∣ hits (· = r) x y + e * pointHit (· = r-1) x y := by
  rw [hits_count,pointHit]
  by_cases a : hammingDist x y = r-1
  · rw [a,ite_eq_right (by omega : r-1-1 ≠ r),ite_eq_left (by omega : r-1+1 = r),
      ite_eq_left rfl,zero_add,mul_one]
    exact dn
  by_cases b : hammingDist x y = r+1
  · rw [ite_eq_right a,mul_zero,add_zero,b,ite_eq_left (by omega : r+1-1 = r),
      ite_eq_right (by omega : r+1+1 ≠ r),add_zero]
  · rw [ite_eq_right a,mul_zero,add_zero,
      ite_eq_right (by omega : hammingDist x y - 1 ≠ r),
      ite_eq_right (by omega : hammingDist x y + 1 ≠ r)]
    simp

/-- Count a full open neighborhood and round up before summing over words. -/
theorem exactNeighborhoodLower (cov : Exact r C) (rp : 1 ≤ r)
    (lt : t < r+1) (nt : r+1 ∣ n+t) (ne : r+1 ∣ n-(r-1)+e) :
    (n+t)*2^n ≤ (n*n.choose r + e*n.choose (r-1))*C.card := by
  have localBound (x : Word n) : n+t ≤ ∑ y ∈ C,
      (hits (· = r) x y + e * pointHit (· = r-1) x y) := by
    apply roundMultiple _ lt nt
    · exact dvd_sum (fun y _ => exactHitDiv x y rp ne)
    · rw [sum_add_distrib]
      exact (hits_local (p:=(· = r)) cov x).trans (Nat.le_add_right _ _)
  have h := sum_le_sum (s:=univ) (fun x _ => localBound x)
  simp only [sum_const,card_univ,wordCard,smul_eq_mul,sum_add_distrib,←mul_sum] at h
  rw [mul_comm (2^n)] at h
  apply h.trans
  have h1 := hits_total (C:=C) (V:=n.choose r) (p:=(· = r)) (fun y => by
    convert sphereCap y r using 3)
  have h2 := pointTotal (C:=C) (V:=n.choose (r-1)) (p:=(· = r-1)) (fun y => by
    convert sphereCap y (r-1) using 3)
  exact (Nat.add_le_add h1 (Nat.mul_le_mul_left e h2)).trans_eq (by ring)

theorem ballHitDiv (x y : Word n) (rp : 1 ≤ r) (dn : r+1 ∣ n+1+t) :
    r+1 ∣ hits (· ≤ r) x y + pointHit (· ≤ r) x y + t * pointHit (· ≤ r-1) x y := by
  rw [hits_count,pointHit,pointHit]
  have bound : hammingDist x y ≤ n := by
    simpa using (hammingDist_le_card_fintype (x:=x) (y:=y))
  by_cases a : hammingDist x y ≤ r-1
  · convert dn using 1
    split_ifs <;> omega
  by_cases b : hammingDist x y ≤ r+1
  · have eq : hammingDist x y = r ∨ hammingDist x y = r+1 := by omega
    convert dvd_refl (r+1) using 1
    split_ifs <;> omega
  · convert dvd_zero (r+1) using 1
    split_ifs <;> omega

/-- Binary van Wee inequality, expressed using the residue t. -/
theorem ballNeighborhoodLower (cov : Covers r C) (rp : 1 ≤ r)
    (lt : t < r+1) (nt : r+1 ∣ n+1+t) :
    (n+1+t)*2^n ≤ ((n+1)*volume n r + t*volume n (r-1))*C.card := by
  have localBound (x : Word n) : n+1+t ≤ ∑ y ∈ C,
      (hits (· ≤ r) x y + pointHit (· ≤ r) x y + t * pointHit (· ≤ r-1) x y) := by
    apply roundMultiple _ lt nt
    · exact dvd_sum (fun y _ => ballHitDiv x y rp nt)
    · rw [sum_add_distrib,sum_add_distrib]
      exact (Nat.add_le_add (hits_local (p:=(· ≤ r)) cov x)
        (pointLocal (p:=(· ≤ r)) cov x)).trans (Nat.le_add_right _ _)
  have h := sum_le_sum (s:=univ) (fun x _ => localBound x)
  simp only [sum_const,card_univ,wordCard,smul_eq_mul,sum_add_distrib,←mul_sum] at h
  rw [mul_comm (2^n)] at h
  apply h.trans
  have h1 := hits_total (C:=C) (V:=volume n r) (p:=(· ≤ r)) (fun y => by
    convert ballCap y r using 3)
  have h2 := pointTotal (C:=C) (V:=volume n r) (p:=(· ≤ r)) (fun y => by
    convert ballCap y r using 3)
  have h3 := pointTotal (C:=C) (V:=volume n (r-1)) (p:=(· ≤ r-1)) (fun y => by
    convert ballCap y (r-1) using 3)
  exact (Nat.add_le_add (Nat.add_le_add h1 h2) (Nat.mul_le_mul_left t h3)).trans_eq (by ring)

end
end Astra.Hamming
