import V88.MarkedEstimate
import Mathlib.Tactic.LinearCombination

/-! The discriminant map on the line. The variables satisfy
0 < a < b. A is the product of the three primary parameters and B is the
product of the three extra linear factors in the four by four cuts. -/
namespace V88.SixPoint
open UniqueFactorizationMonoid
noncomputable section

def A (a b : ℕ) := a*b*(a+b)
def B (a b : ℕ) := (a+2*b)*(2*a+b)*(b-a)
def D (a b : ℕ) := a^2+a*b+b^2

theorem discriminant {a b : ℕ} (h : a ≤ b) :
    27*(A a b)^2 + (B a b)^2 = 4*(D a b)^3 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold A B D
  rw [Nat.add_sub_cancel_left]
  ring

theorem coprime_AD {a b : ℕ} (h : Nat.Coprime a b) :
    (A a b).Coprime (D a b) := by
  have ha : a.Coprime (D a b) := by
    rw [show D a b = b^2+(a+b)*a by unfold D; ring,Nat.coprime_add_mul_right_right]
    exact h.pow_right _
  have hb : b.Coprime (D a b) := by
    rw [show D a b = a^2+(a+b)*b by unfold D; ring,Nat.coprime_add_mul_right_right]
    exact h.symm.pow_right _
  have hc : (a+b).Coprime (a*b) := by
    rw [Nat.coprime_mul_iff_right,Nat.coprime_self_add_left,Nat.coprime_add_self_left]
    exact ⟨h.symm,h⟩
  have hd : (a+b).Coprime (D a b) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    let g := Nat.gcd (a+b) (D a b)
    have h₁ : g ∣ a+b := Nat.gcd_dvd_left _ _
    have h₂ : g ∣ D a b := Nat.gcd_dvd_right _ _
    have h₃ : g ∣ D a b + a*b := by
      rw [show D a b + a*b = (a+b)^2 by unfold D;ring]
      exact dvd_pow h₁ (by decide)
    have h₄ : g ∣ a*b := (Nat.dvd_add_right h₂).mp h₃
    exact Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd h₁ h₄)
  exact Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨ha,hb⟩,hd⟩

theorem content {a b : ℕ} (h : Nat.Coprime a b) :
    (27*(A a b)^2).gcd (4*(D a b)^3) ∣ 108 := by
  have h1 := (Nat.gcd_dvd_left (27*(A a b)^2) (4*(D a b)^3)).trans
    (mul_dvd_mul_right (by decide : 27 ∣ 108) ((A a b)^2))
  have h2 := (Nat.gcd_dvd_right (27*(A a b)^2) (4*(D a b)^3)).trans
    (mul_dvd_mul_right (by decide : 4 ∣ 108) ((D a b)^3))
  have he := Nat.dvd_gcd h1 h2
  rw [Nat.gcd_mul_left,(((coprime_AD h).pow_left 2).pow_right 3).gcd_eq_one,mul_one] at he
  exact he

theorem D_upper (a b : ℕ) : D a b ≤ (a+b)^2 := by
  unfold D
  nlinarith

theorem D_lower (a b : ℕ) : (a+b)^6 ≤ 2*(4*(D a b)^3) := by
  have he : (a+b)^2 ≤ 2*D a b := by unfold D; nlinarith
  calc
    _ = ((a+b)^2)^3 := by ring
    _ ≤ (2*D a b)^3 := by gcongr
    _ = _ := by ring

theorem normalize {x y z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (e : x+y=z) (bound : Nat.gcd x z ∣ 108) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r.Coprime s ∧ z ≤ 108*(r+s) ∧ r*s*(r+s) ∣ x*y*z := by
  subst z
  rw [Nat.add_comm x y,Nat.gcd_add_self_right] at bound
  let g := Nat.gcd x y
  let r := x/g
  let s := y/g
  have he : g*r=x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have he' : g*s=y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have ha : g*(r+s)=x+y := by rw [mul_add,he,he']
  refine ⟨r,s,?_,?_, Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hx),?_,?_⟩
  · exact Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at he; omega)
  · exact Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at he'; omega)
  · exact ha ▸ Nat.mul_le_mul_right (r+s) (Nat.le_of_dvd (by decide : 0 < 108) bound)
  · exact mul_dvd_mul (mul_dvd_mul ⟨g,by rw [mul_comm,he]⟩ ⟨g,by rw [mul_comm,he']⟩)
      ⟨g,by rw [mul_comm,ha]⟩

end
end V88.SixPoint
