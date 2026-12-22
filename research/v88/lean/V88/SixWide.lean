import V88.SixLoss

/-! A second elementary cover permits a converse using the designated
third determinant alone, even for summands which are nearly equal. -/
namespace V88.SixPoint
noncomputable section

theorem wide_normalize {x y : ℕ} (hx : 0 < x) (wide : 3*x ≤ y)
    (bound : Nat.gcd x y ∣ 4) :
    ∃ r s : ℕ, 0 < r ∧ r < s ∧ r.Coprime s ∧ r+s ≤ 2*(s-r) ∧
      x+y ≤ 4*(r+s) ∧ A r s ∣ x*y*(x+y) := by
  let g := Nat.gcd x y
  let r := x/g
  let s := y/g
  have he : g*r=x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have he' : g*s=y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have ha : g*(r+s)=x+y := by rw [mul_add,he,he']
  have hp : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have hm : 0 < r := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at he; omega)
  have hs : 3*r ≤ s := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_left_comm,he,he']
    exact wide
  refine ⟨r,s,hm,by omega,Nat.coprime_div_gcd_div_gcd hp,by omega,?_,?_⟩
  · exact ha ▸ Nat.mul_le_mul_right (r+s) (Nat.le_of_dvd (by decide : 0 < 4) bound)
  · exact mul_dvd_mul (mul_dvd_mul ⟨g,by rw [mul_comm,he]⟩ ⟨g,by rw [mul_comm,he']⟩)
      ⟨g,by rw [mul_comm,ha]⟩

theorem second_cover {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (co : Nat.Coprime a b) (small : 2*(b-a) ≤ a+b) :
    ∃ r s : ℕ, 0 < r ∧ r < s ∧ r.Coprime s ∧ r+s ≤ 2*(s-r) ∧
      2*ht (a+b) ≤ ht (r+s)+ht 4 ∧
      rad (A r s) ≤ rad (A a b)+ht (a+b)+ht 4 := by
  have hb : 0 < b := by omega
  have hd : 0 < b-a := by omega
  have hc : 0 < a+b := by omega
  have eq : (b-a)^2+4*(a*b) = (a+b)^2 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lt.le
    rw [Nat.add_sub_cancel_left]
    ring
  have h1 : (b-a).Coprime a := by
    rw [← Nat.coprime_self_add_left, Nat.add_sub_of_le lt.le]
    exact co.symm
  have h2 : (b-a).Coprime b := by
    have e : (b-a).Coprime ((b-a)+a) := Nat.coprime_self_add_right.mpr h1
    rwa [Nat.sub_add_cancel lt.le] at e
  have h3 := ((h1.mul_right h2).pow_left 2)
  have hg : ((b-a)^2).gcd (4*(a*b)) ∣ 4 :=
    (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) h3).dvd_of_dvd_mul_right
      (Nat.gcd_dvd_right _ _)
  have hw : 3*(b-a)^2 ≤ 4*(a*b) := by
    have he := Nat.pow_le_pow_left small 2
    nlinarith
  obtain ⟨r,s,hr,hs,hco,hwide,hu,hv⟩ := wide_normalize (by positivity) hw hg
  rw [eq] at hu hv
  refine ⟨r,s,hr,hs,hco,hwide,?_,?_⟩
  · have e := ht_mono (by positivity) hu
    rw [ht_pow,Nat.cast_ofNat,ht_mul (by decide) (by omega)] at e
    linarith
  · have u := rad_mono hv (by positivity)
    have v := rad_mul ((b-a)^2*(4*(a*b))) ((a+b)^2)
    have t := rad_mul ((b-a)^2) (4*(a*b))
    rw [rad_pow _ (by decide : 0 < 2)] at v t
    have w := rad_mul 4 (a*b)
    unfold A at u ⊢
    rw [rad_abc co]
    linarith [rad_mul a b,rad_le (by decide : 0 < 4),rad_le hd,
      ht_mono hd (show b-a ≤ a+b by omega)]

def WideAt (δ C : ℝ) :=
  ∀ a b : ℕ, 0 < a → a < b → a.Coprime b → a+b ≤ 2*(b-a) →
    (1-δ)*ht (a+b) ≤ rad (A a b) + C

theorem extend_sorted {δ C : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1) (h : WideAt δ C)
    (a b : ℕ) (ha : 0 < a) (lt : a < b) (co : a.Coprime b) :
    (1-2*δ)*ht (a+b) ≤ rad (A a b) + (C+2*ht 4) := by
  have hp := ht_nonneg (by decide : 0 < 4)
  have hc := ht_nonneg (by omega : 0 < a+b)
  rcases le_total (a+b) (2*(b-a)) with hw|hw
  · linarith [h a b ha lt co hw,mul_nonneg hd hc]
  obtain ⟨r,s,hr,hs,hco,hwide,hu,hv⟩ := second_cover ha lt co hw
  linarith [h r s hr hs hco hwide,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hd'),
    mul_nonneg hd hp]

theorem extend_all {δ C : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1) (h : WideAt δ C) :
    ∃ K : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      (1-2*δ)*ht (a+b) ≤ rad (A a b) + K := by
  refine ⟨max (C+2*ht 4) 0, fun a b ha hb co => ?_⟩
  rcases lt_trichotomy a b with hl|he|hg
  · exact (extend_sorted hd hd' h a b ha hl co).trans (by gcongr; exact le_max_left _ _)
  · subst b
    have := (Nat.coprime_self a).mp co
    subst a
    have h2 : rad (A 1 1) = ht 2 := by
      change rad 2 = ht 2
      rw [show rad 2 = ∑ p ∈ Nat.primeFactors 2, ht p from (Mark.logs_radical 2).symm,
        Nat.prime_two.primeFactors,Finset.sum_singleton]
    rw [h2]
    norm_num
    linarith [mul_nonneg hd (ht_nonneg (by decide : 0 < 2)),le_max_right (C+2*ht 4) 0]
  · rw [show A a b = A b a by unfold A;ring,Nat.add_comm a b]
    exact (extend_sorted hd hd' h b a hb hg co.symm).trans (by gcongr; exact le_max_left _ _)

end
end V88.SixPoint
