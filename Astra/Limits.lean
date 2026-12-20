module

public import Astra.Bound
public import Astra.Counting
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Asymptotic optimality for all binary lengths

The two limits are ordinary limits over the natural numbers. The minimum
ranges over *all* sets of words. A distance is measured by Mathlib's
hammingDist, with equality for the first theorem and inequality for the second.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Filter Topology
noncomputable section

def exactDensity (r n : ℕ) : ℝ :=
  (minimumSize n (Exact r) : ℝ) * n.choose r / 2^n

def ballDensity (r n : ℕ) : ℝ :=
  (minimumSize n (Covers r) : ℝ) * volume n r / 2^n

variable {n u r b v : ℕ}

theorem densityUpper (up : 1 ≤ u) (vol : r.factorial * v ≤ (n+r)^r)
    (bound : u^(2*r+1)*(n+r)^r*b ≤ (u+4)^(2*r+1)*r.factorial*2^n) :
    (b:ℝ) * v / 2^n ≤ (1 + 4/(u:ℝ))^(2*r+1) := by
  have nat : b*v*u^(2*r+1) ≤ (u+4)^(2*r+1)*2^n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos r)
    calc
      _ = u^(2*r+1) * (r.factorial * v) * b := by ring
      _ ≤ u^(2*r+1) * (n+r)^r * b :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ vol)
      _ ≤ _ := bound.trans_eq (by ring)
  have pos : 0 < (u:ℝ) := by exact_mod_cast up
  rw [show 1 + 4/(u:ℝ) = (u+4)/u by field_simp,div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast nat

theorem smallFactor (r : ℕ) {x : ℝ} (hx : 1 < x) :
    ∃ u : ℕ, 1 ≤ u ∧ (1+4/(u:ℝ))^(2*r+1) < x := by
  have vanish : Tendsto (fun u : ℕ => 4/(u:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have lim : Tendsto (fun u : ℕ => (1 + 4/(u:ℝ))^(2*r+1)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).add vanish).pow (2*r+1)
  exact ((eventually_ge_atTop (1:ℕ)).and (lim.eventually (gt_mem_nhds hx))).exists

/-- An explicit eventual existence statement, without taking any minimum. -/
theorem exactCoverEventually (rp : 1 ≤ r) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ C : Finset (Word n), (∀ x, ∃ y ∈ C, hammingDist x y = r) ∧
      (C.card:ℝ) * n.choose r < (1+ε)*2^n := by
  obtain ⟨u,up,hu⟩ := smallFactor r (show 1 < 1+ε by linarith)
  obtain ⟨N,hN⟩ := uniformBound rp up
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨C,cov,bound⟩ := hN n hn
  have v := (Nat.mul_le_mul_left r.factorial (sphere_le_ball n r)).trans (volumeBound n r)
  exact ⟨C,cov,(div_lt_iff₀ (by positivity : 0 < (2:ℝ)^n)).mp
    ((densityUpper up v bound).trans_lt hu)⟩

theorem densityLimit (rp : 1 ≤ r) (V : ℕ → ℕ) (p : ∀ n : ℕ, Finset (Word n) → Prop)
    (vol : ∀ n, r.factorial * V n ≤ (n+r)^r)
    (lower : ∀ n C, p n C → 2^n ≤ C.card * V n)
    (weaker : ∀ n C, Exact r C → p n C) :
    Tendsto (fun n => (minimumSize n (p n) : ℝ) * V n / 2^n) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨N,hN⟩ := uniformBound rp (le_refl 1)
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨C,hC,_⟩ := hN n hn
    obtain ⟨B,hB,sz⟩ := minimum_attained (weaker n C hC)
    apply lt_of_lt_of_le hx
    rw [le_div_iff₀ (by positivity : 0 < (2:ℝ)^n),one_mul,←sz]
    exact_mod_cast lower n B hB
  · intro x hx
    obtain ⟨u,up,hu⟩ := smallFactor r hx
    obtain ⟨N,hN⟩ := uniformBound rp up
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨C,hC,h⟩ := hN n hn
    exact (densityUpper up (vol n)
      ((Nat.mul_le_mul_left _ (minimum_le (weaker n C hC))).trans h)).trans_lt hu

/-- The optimal exact-distance density tends to one at every fixed positive radius. -/
theorem exactDensity_tendsto_one (r : ℕ) (rp : 1 ≤ r) :
    Tendsto (exactDensity r) atTop (𝓝 1) :=
  densityLimit rp (fun n => n.choose r) (fun _ => Exact r)
    (fun n => (Nat.mul_le_mul_left _ (sphere_le_ball n r)).trans (volumeBound n r))
    (fun _ _ h => exactLower h) (fun _ _ h => h)

/-- Conjecture 1.1 of Krivelevich, Sudakov and Vu for binary ball covers.
In fact the whole sequence converges. -/
theorem ballDensity_tendsto_one (r : ℕ) (rp : 1 ≤ r) :
    Tendsto (ballDensity r) atTop (𝓝 1) :=
  densityLimit rp (fun n => volume n r) (fun _ => Covers r)
    (fun n => volumeBound n r) (fun _ _ h => ballLower h) (fun _ _ h => h.covers)

end
end Astra.Hamming
