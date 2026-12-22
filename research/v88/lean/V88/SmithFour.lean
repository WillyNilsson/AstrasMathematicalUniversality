import V88.RadLog
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation

/-! The size-four Smith representatives. Their rank and determinant
measurements are taken over the actual residue fields and integers. -/
namespace V88.SixPoint
open Matrix Finset Real
noncomputable section

def smith {K : Type} [CommRing K] (m s : K) : Matrix (Fin 4) (Fin 4) K :=
  diagonal ![1,m,m,m*s]

theorem smith_det {K : Type} [CommRing K] (m s : K) :
    (smith m s).det = m^3*s := by
  rw [smith,det_diagonal]
  simp [Fin.prod_univ_succ]
  ring

theorem smith_rank {K : Type} [Field K] [DecidableEq K] (m s : K) :
    (smith m s).rank = if m = 0 then 1 else if s = 0 then 3 else 4 := by
  rw [smith,rank_diagonal,Fintype.card_subtype,card_filter]
  by_cases hm : m = 0
  · simp [Fin.sum_univ_succ,hm]
  by_cases hs : s = 0
  · simp [Fin.sum_univ_succ,hm,hs]
  simp [Fin.sum_univ_succ,hm,hs]

def height (m s : ℕ) := ht (smith (m:ℤ) (s:ℤ)).det.natAbs / 4

theorem height_eq {m s : ℕ} (hm : 0 < m) (hs : 0 < s) :
    height m s = (3*ht m+ht s)/4 := by
  rw [height,smith_det,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_natCast,
      ht_mul (by positivity) hs,ht_pow,Nat.cast_ofNat]

def residue (m s p : ℕ) : ℕ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    (smith (m : ZMod p) (s : ZMod p)).rank
  else 4

theorem residue_eq {p : ℕ} (m s : ℕ) (hp : p.Prime) :
    residue m s p = if p ∣ m then 1 else if p ∣ s then 3 else 4 := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [residue,dite_eq_left hp]
  simpa only [ZMod.natCast_eq_zero_iff] using smith_rank (m : ZMod p) (s : ZMod p)

def τ := log (4/3) / log 4

theorem τ_pos : 0 < τ := div_pos (log_pos (by norm_num)) (log_pos (by norm_num))

theorem τ_lt : τ < 1 := by
  rw [τ,div_lt_one (log_pos (by norm_num : (1:ℝ) < 4))]
  exact log_lt_log (by norm_num) (by norm_num)

def cut (m s : ℕ) :=
  ∑ p ∈ (m*s).primeFactors, ht p * (log (4/(residue m s p : ℝ))/log 4)

theorem cut_eq {m s : ℕ} (hm : 0 < m) (hs : 0 < s) :
    cut m s = rad m + τ * ∑ p ∈ s.primeFactors \ m.primeFactors, ht p := by
  have one : log (4:ℝ) ≠ 0 := (log_pos (by norm_num)).ne'
  have e : rad m = ∑ p ∈ m.primeFactors, ht p := (Mark.logs_radical m).symm
  rw [cut,Nat.primeFactors_mul hm.ne' hs.ne',← union_sdiff_self_eq_union,
    sum_union disjoint_sdiff, e, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro p hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    simp [residue_eq m s pr,dv,one]
  · apply sum_congr rfl
    intro p hp
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp ha
    have nd : ¬ p ∣ m := fun e => hb (Nat.mem_primeFactors.mpr ⟨pr,e,hm.ne'⟩)
    simp [residue_eq m s pr,dv,nd,τ,mul_comm]

end
end V88.SixPoint
