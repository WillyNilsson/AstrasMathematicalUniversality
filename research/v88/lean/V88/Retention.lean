import V88.Tilt

/-! A one-prime congruence estimate on powers gives quantitative retention. -/

open Filter Real
open scoped Classical

noncomputable section

namespace V88.Retain

variable {I : Type} (P : Costs I)

/-- Eventual form of the one-prime condition at one nonzero base tensor.
Here L is the log of the upper bound on the size per copy. All exponents
and all integral arrays of the power format are tested. -/
def PowerTest (p : ℕ) (X : I → ℤ) (L : ℝ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → c < P.r X → ∀ a : ℝ, L < a →
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, (n:ℝ)*a ≤ (b:ℝ)*log p →
      ∀ W : (Fin n → I) → ℤ,
        (∀ x, (p:ℤ)^b ∣ full n X x - W x) → c^n < P.onPow n W

theorem depth (j n : ℕ) {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (n:ℝ)*((1-t)*((j:ℝ)*u)) ≤ ((j * (n-⌊t * (n:ℝ)⌋₊):ℕ):ℝ)*u := by
  have hf := Nat.floor_le (mul_nonneg ht (Nat.cast_nonneg n : (0:ℝ) ≤ n))
  have hl : ⌊t * (n:ℝ)⌋₊ ≤ n := by
    exact_mod_cast hf.trans (mul_le_of_le_one_left (by positivity) ht')
  rw [Nat.cast_mul, Nat.cast_sub hl]
  calc
    _ = (j:ℝ)*((n:ℝ) - t*n)*u := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hf _) (by positivity)) hu

theorem strict (p j : ℕ) (X B : I → ℤ) (L z t : ℝ) (hp : 1 < p) (hz : 1 < z)
    (test : PowerTest P p X L) (hXB : ∀ i, (p:ℤ)^j ∣ X i - B i)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : L < (1-t)*((j:ℝ)*log p)) :
    z^t * P.r X ≤ P.r X + z*P.r B := by
  have hz0 : 0 < z := by linarith
  have hzt := Real.rpow_pos_of_pos hz0 t
  have hp0 : 0 < log p := Real.log_pos (by exact_mod_cast hp)
  by_contra! h
  have hc : (P.r X + z*P.r B) / z^t < P.r X :=
    (div_lt_iff₀ hzt).mpr (by rwa [mul_comm (P.r X)])
  have hnn := div_nonneg (add_nonneg (P.nn X) (mul_nonneg hz0.le (P.nn B))) hzt.le
  obtain ⟨n, hn⟩ := (test _ hnn hc _ ha).exists
  have hW := hn (j * (n-⌊t * (n:ℝ)⌋₊)) (depth j n hp0.le ht ht')
    (kept X B (above n t)) (precision X B p j _ hXB)
  exact (not_lt_of_ge (tilt P X B n t z hz)) hW

theorem quantitative (p j : ℕ) (X B : I → ℤ) (L z : ℝ)
    (hp : 1 < p) (hj : 0 < j) (hz : 1 < z) (hX : 0 < P.r X) (hL : 0 ≤ L)
    (test : PowerTest P p X L) (hXB : ∀ i, (p:ℤ)^j ∣ X i - B i) :
    z ^ (1 - L / ((j:ℝ)*log p)) ≤ 1 + z*(P.r B / P.r X) := by
  let δ := 1 - L / ((j:ℝ)*log p)
  let A := 1 + z*(P.r B / P.r X)
  have hz0 : 0 < z := by linarith
  have hz' := Real.log_pos hz
  have hA : 1 ≤ A :=
    le_add_of_nonneg_right (mul_nonneg hz0.le (div_nonneg (P.nn B) hX.le))
  have hA0 : 0 < A := by linarith
  have hp0 : 0 < log p := Real.log_pos (by exact_mod_cast hp)
  have hb : 0 < (j:ℝ)*log p := mul_pos (by exact_mod_cast hj) hp0
  have hδ : δ ≤ 1 := sub_le_self _ (div_nonneg hL hb.le)
  change z ^ δ ≤ A
  by_contra! h
  have hl : log A / log z < δ :=
    (div_lt_iff₀ hz').mpr ((Real.lt_rpow_iff_log_lt hA0 hz0).mp h)
  obtain ⟨t, hlt, htd⟩ := exists_between hl
  have ht := le_trans (div_nonneg (Real.log_nonneg hA) hz'.le) hlt.le
  have ha : L < (1-t)*((j:ℝ)*log p) := by
    apply (div_lt_iff₀ hb).mp
    unfold δ at htd
    linarith
  have htt := strict P p j X B L z t hp hz test hXB ht (htd.le.trans hδ) ha
  have hbad : A < z^t := (Real.lt_rpow_iff_log_lt hA0 hz0).mpr
    ((div_lt_iff₀ hz').mp hlt)
  have he : A * P.r X = P.r X + z*P.r B := by
    unfold A
    field_simp
  have hbad' := mul_lt_mul_of_pos_right hbad hX
  rw [he] at hbad'
  exact (not_lt_of_ge htt) hbad'

end V88.Retain
