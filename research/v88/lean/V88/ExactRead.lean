import V88.ExactRank

/-! Any nonnegative test of low separated rank that meets the diagonal
can read only a limited number of orthogonal sign rows. -/
namespace V88.ExactSupport
open Finset
noncomputable section

variable {X I S : Type} [Fintype X] [DecidableEq X] [Fintype S] [Nonempty X]

theorem read_bound (t : Finset I) (v w : I → X → ℝ)
    (F : X → X → ℝ) (hF : ∀ i j, 0 ≤ F i j) (hd : ∀ i, 0 < F i i)
    (hr : ∀ x y, F x y = ∑ i ∈ t, v i x * w i y)
    (H : S → X → X → ℝ)
    (ho : ∀ s i j, ∑ y, H s i y * H s j y = if i = j then (Fintype.card X : ℝ) else 0)
    (c : S → X → ℝ) (b : ℝ) (hc : ∀ s y, |c s y| ≤ b)
    (he : ∀ x y, F x y ≠ 0 → ∑ s, H s x y * c s y = 1) :
    (Fintype.card X : ℝ) ≤ (Fintype.card S * (t.card : ℝ) * b)^2 := by
  let R := (Fintype.card S * (t.card : ℝ) * b)^2
  have hh (q : ℝ) (hq : 1 < q) : (Fintype.card X : ℝ) ≤ q * R := by
    obtain ⟨z,hz,hcol⟩ := balance hF hd hq
    let A := entry F z
    have hq0 : 0 < q := by linarith
    have hA : Energy A q := stochastic hq0 (nonneg hF hd hz) (rows hF hd hz) hcol
    have hr' (x y : X) : A x y = ∑ i ∈ t, (v i x / row F z x) * (w i y * z y) := by
      unfold A entry
      rw [hr x y,div_eq_mul_inv,Finset.sum_mul,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    let B (s : S) (x y : X) := H s x y * c s y
    have htot (x y : X) : ∑ s, A x y * B s x y = A x y := by
      rw [← Finset.mul_sum]
      by_cases h : F x y = 0
      · simp [A,entry,h]
      · unfold B
        rw [he x y h,mul_one]
    have hmass : (Fintype.card X : ℝ) =
        ∑ s, ∑ y, dot (A · y) (B s · y) := by
      unfold dot
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (univ : Finset S)) (t := (univ : Finset X)),htot]
      rw [Finset.sum_comm]
      simp [A,rows hF hd hz]
    have hmain : (Fintype.card X : ℝ) ≤ Fintype.card S *
        (t.card * Real.sqrt (q*(b^2 * Fintype.card X))) := by
      apply hmass.trans_le
      rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
      exact Finset.sum_le_sum fun s _ => trace_bound t
        (fun i x => v i x / row F z x) (fun i y => w i y * z y)
        hq0.le (by positivity) hA (orth (H s) (ho s) (c s) b (hc s)) hr'
    have hsq := pow_le_pow_left₀ (by positivity) hmain 2
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at hsq
    apply (mul_le_mul_iff_left₀ (show (0:ℝ) < Fintype.card X by positivity)).mp
    unfold R
    linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  have hR : 0 ≤ R := sq_nonneg _
  have hp : 0 < R + 1 := by positivity
  apply (hh (1+ε/(R+1)) (lt_add_of_pos_right _ (by positivity))).trans
  change _ ≤ R + ε
  rw [add_mul,one_mul]
  exact add_le_add_right ((mul_le_mul_of_nonneg_left (show R ≤ R+1 by linarith)
    (show 0 ≤ ε/(R+1) by positivity)).trans_eq (div_mul_cancel₀ _ hp.ne')) _

end
end V88.ExactSupport
