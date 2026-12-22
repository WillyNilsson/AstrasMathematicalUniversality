import V88.UnitPeriod
import V88.UnitRows

/-! A bounded exact unit reading by reduction modulo one positive reading. -/
namespace V88.UnitRow
noncomputable section

variable {X : Type} [Fintype X] (u D : X → ℤ) {R : ℝ}

theorem positive_reading (test : ∀ p : ℕ, 2 ≤ p → ∃ z ∈ rows u D R 1, ¬ (p:ℤ) ∣ z) :
    ∃ m : ℕ, 0 < m ∧ (m:ℤ) ∈ rows u D R 1 := by
  obtain ⟨z,hz,nd⟩ := test 2 le_rfl
  have nz : z ≠ 0 := by rintro rfl; exact nd (dvd_zero _)
  refine ⟨z.natAbs,Int.natAbs_pos.mpr nz,?_⟩
  rcases le_total 0 z with p | p
  · rwa [show (z.natAbs:ℤ) = z by omega]
  · rw [show (z.natAbs:ℤ) = -z by omega]
    exact minus u D R z hz

theorem correction {n m : ℕ} (ln : n < m) {M : ℝ} (hm : (m:ℝ) ≤ M)
    {k z : ℤ} (hk : 1-z = (m:ℤ)*k) (hz : |(z:ℝ)| ≤ n*M) :
    |(k:ℝ)| ≤ M := by
  have pm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have nn : (n:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt ln
  have rk : (1:ℝ)-z = (m:ℝ)*k := by exact_mod_cast hk
  apply (mul_le_mul_iff_right₀ pm).mp
  calc
    (m:ℝ)*|(k:ℝ)| = |(m:ℝ)*k| := by rw [abs_mul,abs_of_pos pm]
    _ ≤ 1 + |(z:ℝ)| := by
      rw [← rk,sub_eq_add_neg]
      simpa using abs_add_le (1:ℝ) (-(z:ℝ))
    _ ≤ (m:ℝ)*M := by linarith [mul_le_mul_of_nonneg_right nn (pm.le.trans hm)]

theorem join (pr : 0 < R)
    (test : ∀ p : ℕ, 2 ≤ p → ∃ z ∈ rows u D R 1, ¬ (p:ℤ) ∣ z) :
    ∃ h : X → ℤ, ‖vec h‖ ≤ 2*(R*‖vec D‖)*R ∧ h ⬝ᵥ u = 0 ∧ h ⬝ᵥ D = 1 := by
  obtain ⟨m,hm,mem⟩ := positive_reading u D test
  obtain ⟨n,ln,z,hz,eq⟩ := soon (increasing u D R pr.le) (start u D R)
    (add u D R) (minus u D R) test hm
  obtain ⟨k,hk⟩ := eq.dvd
  have pm : (0:ℝ) < m := by exact_mod_cast hm
  have lm : (m:ℝ) ≤ R * ‖vec D‖ := by
    simpa [abs_of_pos pm] using reading u D R mem
  have ck := correction ln lm hk (reading u D R hz)
  have cn : (n:ℝ) ≤ R * ‖vec D‖ := le_trans (by exact_mod_cast ln.le : (n:ℝ) ≤ m) lm
  obtain ⟨v,hv,vu,vd⟩ := mem
  obtain ⟨b,hb,bu,bd⟩ := hz
  refine ⟨b + k • v,?_,?_,?_⟩
  · rw [plus,times]
    apply (norm_add_le ..).trans
    rw [norm_smul,Real.norm_eq_abs]
    have l := mul_le_mul ck (show ‖vec v‖ ≤ R by simpa using hv)
      (norm_nonneg _) (pm.le.trans lm)
    linarith [mul_le_mul_of_nonneg_right cn pr.le]
  · rw [add_dotProduct,smul_dotProduct,bu,vu,smul_zero,add_zero]
  · rw [add_dotProduct,smul_dotProduct,bd,vd,zsmul_eq_mul,Int.cast_id,mul_comm k,← hk]
    ring

end
end V88.UnitRow
