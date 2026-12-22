import V88.Decode
import New.Model.Geodesic.ValuedPoints.AdelicLogBounds

/-! A single exact signed expansion, bounded in house at every output. -/

open Finset NumberField Real
open Fintype (card)
open scoped NumberField.House Classical

noncomputable section

namespace V88.Axis

variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]
    {I : V → Type} [∀ v, Fintype (I v)] {K : Type} [Field K] [NumberField K]

def size (m : ℕ) := √(2 * log (4 * m + 2))

theorem size_spec (m : ℕ) : 0 < size m ∧ 4 * (m : ℝ) ≤ exp (size m ^ 2 / 2) := by
  have pos : 1 < 4 * (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have lp := log_pos pos
  unfold size
  refine ⟨by positivity, ?_⟩
  rw [sq_sqrt (by positivity), mul_div_cancel_left₀ _ (by norm_num), exp_log (by linarith)]
  linarith

def squares {T : Type} [Fintype T] (x : T → 𝓞 K) := ∑ t, ‖x t‖ ^ 2

def distortion (K X : Type) [Field K] [NumberField K] [Fintype X]
    (I : V → Type) [∀ v, Fintype (I v)] (L : ℕ) :=
  (1 + size (card (Tests (K →+* ℂ) X I L))) ^ card V

theorem bounded [∀ v, Nonempty (I v)]
    (x : (∀ v, I v) → 𝓞 K) (u : ∀ v, X → I v → Bool) (L : ℕ)
    (width : ∀ v, √(card (I v)) ≤ (2:ℝ)^L) :
    ∃ D : Rules I L, (∀ v b, Signs.Code b L (D v b)) ∧ ∀ o r,
      ‖contract x (rows u D o r)‖ ≤ distortion K X I L * √(squares x) := by
  let m := card (Tests (K →+* ℂ) X I L)
  let a := size m
  let y (σ : K →+* ℂ) (t : ∀ v, I v) := σ (x t : K)
  obtain ⟨pos,many⟩ := size_spec m
  obtain ⟨D, valid, bound⟩ := simultaneous y u pos L many width
  refine ⟨D,valid,fun o r => ?_⟩
  rw [House.norm_eq_house]
  refine house_le_iff_forall_embedding.mpr fun σ => ?_
  have one (t) : ‖y σ t‖ ≤ ‖x t‖ := by
    rw [House.norm_eq_house]
    exact norm_embedding_le_house _ _
  have small : Signs.energy (y σ) ≤ squares x :=
    sum_le_sum fun t _ => pow_le_pow_left₀ (norm_nonneg _) (one t) _
  have nn : 0 ≤ squares x := sum_nonneg fun _ _ => sq_nonneg _
  change ‖σ _‖ ≤ (1+a) ^ card V * _
  refine (sq_le_sq₀ (norm_nonneg _) (by unfold a; positivity)).mp ?_
  rw [mul_pow, sq_sqrt nn, ← pow_mul, Nat.mul_comm, pow_mul]
  have claim := (bound σ o r).trans
    (mul_le_mul_of_nonneg_left small (pow_nonneg (sq_nonneg _) _))
  simpa only [contract, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul, map_prod,
    map_intCast, y, a] using claim

end V88.Axis
