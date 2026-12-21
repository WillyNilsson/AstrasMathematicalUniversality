module

public import Astra.ManyChecks
public import Astra.SplitWidth
public import Astra.LogRate

/-!
# Quantitative partitions at every length above a polynomial in the seed

A linear seed is sufficient. The lifting statement below works with
arbitrary exact-distance partitions, including nonlinear ones.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Filter Asymptotics
open scoped Classical
noncomputable section

variable {m n r b w t u v q h k a : ℕ} {Y A G I : Type}

def Rich (r u n : ℕ) :=
  ∃ (Y : Type) (_ : Fintype Y), SphereColors n r Y ∧
    u^(2*r+1)*(n+r)^r ≤ (u+4)^(2*r+1)*r.factorial*Fintype.card Y

theorem Rich.estimate (h : Rich r u n) : HasEstimate r u n := by
  obtain ⟨Y,_,col,bd⟩ := h
  obtain ⟨C,cov,x⟩ := col.small
  refine ⟨C,cov,?_⟩
  linarith only [Nat.mul_le_mul_right C.card bd,
    Nat.mul_le_mul_left ((u+4)^(2*r+1)*r.factorial) x]

theorem Rich.colors (up : 1 ≤ u) (h : Rich r u n) :
    ∃ (Y : Type) (_ : Fintype Y), SphereColors n r Y ∧
      (volume n r:ℝ) ≤ (1+4/(u:ℝ))^(2*r+1)*Fintype.card Y := by
  obtain ⟨Y,_,col,bd⟩ := h
  have cmp : u^(2*r+1)*volume n r ≤ (u+4)^(2*r+1)*Fintype.card Y := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos r)
    linarith only [Nat.mul_le_mul_left (u^(2*r+1)) (volumeBound n r),bd]
  have p : (0:ℝ)<u := by exact_mod_cast up
  refine ⟨Y,inferInstance,col,?_⟩
  rw [show (1:ℝ)+4/u=(u+4)/u by field_simp,div_pow,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast cmp

namespace Split

variable {x H : ℕ}

theorem scaleMany (r : ℕ) (big : 128 ≤ x) (first : Dense x) (last : Dense (4*x^2))
    (mp : 0 < m) (small : m ≤ x) (large : 128*x^20 ≤ n) :
    ∃ w t a, Supply w t ∧ ManyChecks r m a ∧ a ≤ t ∧ m*w ≤ n ∧
      x^2*(n+1) ≤ (x^2+50)*(m*a) := by
  have mx : m ≤ x^4 := small.trans (Nat.le_self_pow (by decide) _)
  have size : m ≤ 7*x^4 := by omega
  have mt : m ≤ (4*x^2)^2 := by linarith only [mx,Nat.zero_le m]
  have seed : x^2*m ≤ (x^2+1)*m := Nat.mul_le_mul_right _ (Nat.le_succ _)
  obtain ⟨w,t,src,fit,en,loss⟩ := colorWidth big first mp size seed large
  obtain ⟨a,fac,ap,le,side⟩ := finalFactors big last en
  refine ⟨w,t,a,src,ManyChecks.ofFactors r ap (fun p hp => mt.trans (fac p hp).le),le,fit,?_⟩
  have gain : (x^2+45)*(x^2+1) ≤ x^2*(x^2+50) := by nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < x^2 by positivity)
  linarith only [Nat.mul_le_mul_left (x^2) loss,Nat.mul_le_mul_left ((x^2+45)*m) side,
    Nat.mul_le_mul_right (m*a) gain]

theorem absorb (big : 128 ≤ x) (up : 1 ≤ u) (money : 50*u ≤ x) (pad : u*r ≤ x)
    (large : 128*x^20 ≤ n) (loss : x^2*(n+1) ≤ (x^2+50)*H) :
    u*(n+r) ≤ (u+2)*H := by
  have xp : 0 < x := by omega
  have nx := (Nat.le_self_pow (by decide : 20 ≠ 0) x)
  have bigN : 2*x ≤ n := by omega
  have side : 50*u ≤ x^2 := money.trans (Nat.le_self_pow (by decide) _)
  have gap : u*n ≤ (u+1)*H := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < x^2 by positivity)
    linarith only [Nat.mul_le_mul_left u loss,Nat.mul_le_mul_right H side,
      Nat.zero_le (u*x^2)]
  have fit : x ≤ H := by
    by_contra! h
    linarith only [gap,Nat.mul_le_mul_left u bigN,Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos u),
      Nat.mul_le_mul_left x up,h]
  linarith only [gap,fit,pad]

theorem richPrice (width : u*(n+r) ≤ (u+2)*(m*a))
    (price : (5*u*m)^r ≤ (5*u+5)^r*(r.factorial*H)) :
    u^(2*r+1)*(n+r)^r ≤ (u+4)^(2*r+1)*r.factorial*(H*a^r) := by
  have cost : (u*m)^r ≤ (u+1)^r*(r.factorial*H) := by
    rw [mul_assoc,show 5*u+5=5*(u+1) by ring,mul_pow,mul_pow 5 (u+1),mul_assoc] at price
    exact Nat.le_of_mul_le_mul_left price (by positivity)
  calc
    _ = u*(u^r*(u*(n+r))^r) := by rw [pow_succ',two_mul,pow_add,mul_pow u];ring
    _ ≤ (u+4)*(u^r*((u+2)*(m*a))^r) := by gcongr;omega
    _ = (u+4)*((u+2)^r*a^r)*(u*m)^r := by simp only [mul_pow];ring
    _ ≤ (u+4)*((u+2)^r*a^r)*((u+1)^r*(r.factorial*H)) := Nat.mul_le_mul_left _ cost
    _ ≤ (u+4)*((u+4)^r*a^r)*((u+4)^r*(r.factorial*H)) := by gcongr <;> omega
    _ = _ := by rw [pow_succ',two_mul,pow_add];ring

theorem grow [Fintype Y] (up : 1 ≤ u) (big : 128 ≤ x) (first : Dense x)
    (last : Dense (4*x^2)) (mp : 0 < m) (small : m ≤ x)
    (money : 50*u ≤ x) (pad : u*r ≤ x) (large : 128*x^20 ≤ n)
    (base : SphereColors m r Y)
    (price : (5*u*m)^r ≤ (5*u+5)^r*(r.factorial*Fintype.card Y)) : Rich r u n := by
  obtain ⟨w,t,a,src,checks,le,fit,loss⟩ := scaleMany r big first last mp small large
  obtain ⟨G,_,ord,col⟩ := base.byChecks src checks le fit
  refine ⟨_,inferInstance,col,?_⟩
  rw [Fintype.card_prod,ord]
  exact richPrice (absorb big up money pad large loss) price

end Split

end
end Astra.Hamming
