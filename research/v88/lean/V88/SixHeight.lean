import V88.SixDivisor
import V88.RadLog

/-! Applying one rational abc estimate twice. The second application
uses the degree-six discriminant. No moving-divisor input is assumed. -/
namespace V88.SixPoint
noncomputable section

def ABC : Prop := ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b : ℕ, 0 < a → 0 < b →
  a.Coprime b → (1-ε)*ht (a+b) ≤ rad (A a b) + K

theorem produce {a b : ℕ} (ha : 0 < a) (lt : a < b) (co : Nat.Coprime a b) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r.Coprime s ∧
      6 * ht (a+b) ≤ ht (r+s) + ht 216 ∧
      rad (A r s) ≤ rad (A a b) + rad (B a b) + 2 * ht (a+b) + (ht 27 + ht 4) := by
  have hb : 0 < b := ha.trans lt
  have hc : 0 < a+b := by omega
  have hp : 0 < A a b := by unfold A; positivity
  have hq : 0 < B a b := by
    have := Nat.sub_pos_of_lt lt
    unfold B
    positivity
  have hd : 0 < D a b := by unfold D; positivity
  obtain ⟨r,s,hr,hs,hh,le,dv⟩ := normalize (by positivity) (by positivity)
    (discriminant lt.le) (content co)
  refine ⟨r,s,hr,hs,hh,?_,?_⟩
  · have he : (a+b)^6 ≤ 216*(r+s) :=
      (D_lower a b).trans ((Nat.mul_le_mul_left 2 le).trans_eq (by ring))
    have hi := ht_mono (by positivity) he
    rw [ht_pow,ht_mul (by decide) (by omega)] at hi
    norm_num at hi
    linarith
  · have t := ht_mono hd (D_upper a b)
    rw [ht_pow,Nat.cast_ofNat] at t
    calc
      _ ≤ rad (27*(A a b)^2*(B a b)^2*(4*(D a b)^3)) := rad_mono dv (by positivity)
      _ ≤ (rad 27 + rad ((A a b)^2) + rad ((B a b)^2)) +
          (rad 4 + rad ((D a b)^3)) :=
        (rad_mul _ _).trans (add_le_add
          ((rad_mul _ _).trans (add_le_add_left (rad_mul _ _) _)) (rad_mul _ _))
      _ ≤ _ := by
        rw [rad_pow _ (by decide : 0 < 2),rad_pow _ (by decide : 0 < 2),
          rad_pow _ (by decide : 0 < 3)]
        linarith [rad_le hd,rad_le (by decide : 0 < 27),rad_le (by decide : 0 < 4)]

theorem six_estimate {ε K : ℝ} (pos : 0 ≤ ε) (small : ε ≤ 1)
    (abc : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      (1-ε)*ht (a+b) ≤ rad (A a b) + K)
    {a b : ℕ} (ha : 0 < a) (lt : a < b) (co : Nat.Coprime a b) :
    (4-6*ε)*ht (a+b) ≤ rad (A a b)+rad (B a b)+
      (K+ht 27+ht 4+ht 216) := by
  obtain ⟨r,s,hr,hs,hh,h1,h2⟩ := produce ha lt co
  linarith [abc r s hr hs hh,mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr small),
    mul_nonneg pos (ht_nonneg (by decide : 0 < 216))]

end
end V88.SixPoint
