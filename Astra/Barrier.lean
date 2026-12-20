module

public import Astra.Excess
public import Astra.Rate

/-!
# An inverse-length obstacle for all-length estimates

For each fixed r ≥ 2 and for each of the two minimum densities, the
excess multiplied by n is at least r - ε infinitely often, for every
positive ε. At radius two the exact-sphere inequality is already sharp
enough to give 1 + 2/n for every n ≡ 1 mod 3 with n ≥ 4.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Filter Topology Asymptotics
open scoped Classical
noncomputable section

variable {n r s k t i e V U : ℕ}

theorem exactUniv (rn : r ≤ n) : Exact r (univ : Finset (Word n)) := by
  obtain ⟨A,_,size⟩ := exists_subset_card_eq
    (show r ≤ (univ : Finset (Fin n)).card by simpa)
  intro x
  obtain ⟨y,d,_⟩ := flip unitColumn A x
  exact ⟨y,mem_univ _,d.trans size⟩

theorem sphereStep (rn : 2*r ≤ n) (rp : 1 ≤ r) :
    n * n.choose (r-1) ≤ 2*r * n.choose r := by
  have eq := Nat.choose_succ_right_eq n (r-1)
  rw [Nat.sub_add_cancel rp] at eq
  calc
    _ ≤ 2*(n-(r-1))*n.choose (r-1) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [mul_assoc,mul_comm (n-(r-1)),←eq];ring

theorem volumeStep (rn : 2*r ≤ n) (rp : 1 ≤ r) :
    n * volume n (r-1) ≤ 2*r * volume n r := by
  rw [volume,Nat.sub_add_cancel rp,volume,sum_range_succ' (n:=r),mul_add]
  apply le_trans _ (Nat.le_add_right _ _)
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  have h := mem_range.mp hj
  have one := sphereStep (by omega : 2*(j+1) ≤ n) (by omega)
  rw [Nat.add_sub_cancel] at one
  exact one.trans (Nat.mul_le_mul_right _ (by omega))

theorem excessReal (np : 0 < n) (small : e ≤ r) (step : n*U ≤ 2*r*V)
    (bound : (n+i+r)*2^n ≤ ((n+i)*V+e*U)*s) (p : ℝ)
    (eq : p = (s:ℝ)*V/2^n) :
    (r:ℝ) - i*(p-1) - 2*r*r*p/n ≤ n*(p-1) := by
  have h : (n+i+r)*2^n*n ≤ ((n+i)*n+2*r*r)*(s*V) := by
    calc
      _ ≤ ((n+i)*V+e*U)*s*n := Nat.mul_le_mul_right _ bound
      _ = ((n+i)*n*V+e*(n*U))*s := by ring
      _ ≤ ((n+i)*n*V+r*(2*r*V))*s := Nat.mul_le_mul_right _
        (Nat.add_le_add_left (Nat.mul_le_mul small step) _)
      _ = _ := by ring
  have real : ((n:ℝ)+i+r)*2^n*n ≤ (((n:ℝ)+i)*n+2*r*r)*(s*V:ℝ) := by exact_mod_cast h
  have np' : (0:ℝ) < n := by exact_mod_cast np
  rw [eq]
  field_simp
  linarith only [real]

/-- At these lengths the open-neighborhood bound has no correction term. -/
theorem exactTwoFloor (np : 2 ≤ n) (mod3 : n % 3 = 1) :
    1 + 2/(n:ℝ) ≤ exactDensity 2 n := by
  obtain ⟨C,cov,sz⟩ := minimum_attained (exactUniv np)
  have bd := exactNeighborhoodLower (t:=2) (e:=0) cov (by decide) (by decide)
    (by omega) (by omega)
  rw [zero_mul,add_zero,sz] at bd
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [exactDensity]
  field_simp
  have real : ((n:ℝ)+2)*2^n ≤ n*(n.choose 2:ℝ)*(minimumSize n (Exact 2):ℝ) :=
    by exact_mod_cast bd
  linarith only [real]

theorem exactObstacle (rp : 2 ≤ r) (rn : 2*r ≤ n) (res : r+1 ∣ n-1) :
    (r:ℝ) - 0*(exactDensity r n-1) - 2*r*r*exactDensity r n/n ≤ n*(exactDensity r n-1) := by
  obtain ⟨C,cov,sz⟩ := minimum_attained (exactUniv (show r ≤ n by omega))
  have nt : r+1 ∣ n+r := by
    rw [show n+r=n-1+(r+1) by omega]
    exact dvd_add res (dvd_refl _)
  have ne : r+1 ∣ n-(r-1)+(r-2) := by rw [show n-(r-1)+(r-2)=n-1 by omega];exact res
  have bd := exactNeighborhoodLower cov (by omega) (by omega : r < r+1) nt ne
  rw [sz] at bd
  simpa only [Nat.cast_zero] using excessReal (i:=0) (e:=r-2) (by omega : 0 < n) (by omega)
    (sphereStep rn (by omega)) bd (exactDensity r n) rfl

theorem ballObstacle (rp : 2 ≤ r) (rn : 2*r ≤ n) (res : r+1 ∣ n) :
    (r:ℝ) - 1*(ballDensity r n-1) - 2*r*r*ballDensity r n/n ≤ n*(ballDensity r n-1) := by
  obtain ⟨C,cov,sz⟩ := minimum_attained (exactUniv (show r ≤ n by omega)).covers
  have nt : r+1 ∣ n+1+r := by
    rw [show n+1+r=n+(r+1) by omega]
    exact dvd_add res (dvd_refl _)
  have bd := ballNeighborhoodLower cov (by omega) (by omega : r < r+1) nt
  rw [sz] at bd
  simpa only [Nat.cast_one] using excessReal (i:=1) (e:=r) (by omega : 0 < n) (by omega)
    (volumeStep rn (by omega)) bd (ballDensity r n) rfl

theorem arbitrarilyLargeExcess {f : ℕ → ℝ} (converges : Tendsto f atTop (𝓝 1)) (i : ℝ)
    (j : ℕ) (bound : ∀ n ≥ 2*r, r+1 ∣ n-j →
      (r:ℝ) - i*(f n-1) - 2*r*r*f n/n ≤ n*(f n-1))
    {ε : ℝ} (ep : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, (r:ℝ)-ε ≤ n*(f n-1) := by
  have lim : Tendsto (fun n => (r:ℝ) - i*(f n-1) - 2*r*r*f n/n) atTop (𝓝 (r:ℝ)) := by
    have d := (converges.const_mul (2*(r:ℝ)*r)).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    have step := (converges.sub (tendsto_const_nhds (x:=(1:ℝ)))).const_mul i
    simpa using ((tendsto_const_nhds (x:=(r:ℝ))).sub step).sub d
  have below := lim.eventually_const_le (show (r:ℝ)-ε < r by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.1 below
  rw [frequently_atTop]
  intro A
  let k := N+A+2*r
  let n := (r+1)*k+j
  have h : N+A+2*r ≤ (r+1)*k := Nat.le_mul_of_pos_left _ (by omega)
  have div : r+1 ∣ n-j := by unfold n;rw [Nat.add_sub_cancel];exact dvd_mul_right _ _
  exact ⟨n,by unfold n;omega,(hN n (by unfold n;omega)).trans (bound n (by unfold n;omega) div)⟩

theorem exactExcessOften (rp : 2 ≤ r) {ε : ℝ} (ep : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, (r:ℝ)-ε ≤ n*(exactDensity r n-1) :=
  arbitrarilyLargeExcess (exactDensity_tendsto_one r (by omega)) 0 1
    (fun _ rn h => exactObstacle rp rn h) ep

theorem ballExcessOften (rp : 2 ≤ r) {ε : ℝ} (ep : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, (r:ℝ)-ε ≤ n*(ballDensity r n-1) :=
  arbitrarilyLargeExcess (ballDensity_tendsto_one r (by omega)) 1 0
    (fun _ rn h => ballObstacle rp rn h) ep

theorem noLittleO {f : ℕ → ℝ} (h : ∃ᶠ n : ℕ in atTop, (1:ℝ) ≤ n*(f n-1)) :
    ¬ ((fun n => f n-1) =o[atTop] (fun n : ℕ => (n:ℝ)⁻¹)) := by
  intro small
  have upper := small.def (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨n,low,hi,pos⟩ := (h.and_eventually (upper.and (eventually_ge_atTop (1:ℕ)))).exists
  have np : (0:ℝ) < n := by exact_mod_cast pos
  simp only [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr np)] at hi
  rw [←div_eq_mul_inv,le_div_iff₀ np] at hi
  have le := mul_le_mul_of_nonneg_right (le_abs_self (f n - 1)) np.le
  linarith

theorem neitherLittleO (r : ℕ) (rp : 2 ≤ r) :
    ¬ ((fun n => exactDensity r n - 1) =o[atTop] (fun n : ℕ => (n:ℝ)⁻¹)) ∧
    ¬ ((fun n => ballDensity r n - 1) =o[atTop] (fun n : ℕ => (n:ℝ)⁻¹)) := by
  have ep : (0:ℝ) < r-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  constructor
  · exact noLittleO (f:=exactDensity r)
      ((exactExcessOften rp ep).mono (fun _ h => by linarith))
  · exact noLittleO (f:=ballDensity r)
      ((ballExcessOften rp ep).mono (fun _ h => by linarith))

end
end Astra.Hamming
