import V88.Crossing

/-!
Limit of the two integer factorizations for one fixed placement.
The number of auxiliary sites is fixed, even as the alphabets grow.
-/

open Tensor Real Filter Topology
open OAI.NumberTheory.Transcendence.Shared.SpectralBooks Fermion
open Fintype (card)

noncomputable section

namespace V88.Crossing

variable {K V : Type} [ValuedSeminormedRing K] [Fintype V] [Nonempty V]

def rate (A : Type) [Fintype A] (n : ℕ) := logb 2 (card A) / n

private theorem scaled (F : Functional K V) (i j k l p q r s : V)
    (H E : ℕ) (d : ℤ) (n : ℕ) (hn : 0 < n) [Nonempty (Label H)]
    [Nonempty ↥(states (E : ℤ))] [Nonempty (Channel H (PlusStates H E d))]
    [Nonempty (Channel H (MinusStates H E d))] :
    F.dist i j * rate (Label H) n + F.dist k l * rate ↥(states (E : ℤ)) n ≤
      max (cost F i j k l p q (rate (Label H) n) (rate ↥(states (E : ℤ)) n)
               (rate (Channel H (PlusStates H E d)) n))
          (cost F i j l k r s (rate (Label H) n) (rate ↥(states (E : ℤ)) n)
               (rate (Channel H (MinusStates H E d)) n)) + F.ghzRate id / n := by
  obtain ⟨B,hB⟩ := pairing_left_inverse H
  have h := coefficientIdentity_of_truncated
    (truncatedIdentity_of_laurent laurentCrossingIdentity)
  obtain ⟨A,hA⟩ := exists_integral_factors h
    (fun i j hij => by simp [pairing, stateMinor, Ne.symm hij]) H E d B hB
  have hc := finite F i j k l p q r s A hA
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hc' := div_le_div_of_nonneg_right hc (show 0 ≤ log 2 * n by positivity)
  have last : F.ghzRate id * log 2 / (log 2 * n) = F.ghzRate id / n := by
    field_simp
  rw [add_div, add_div, last, ← max_div_div_right (by positivity)] at hc'
  simpa only [cost, rate, logb, add_div, mul_div_assoc, div_div] using hc'

private theorem positive {f : ℕ → Type} [∀ n, Fintype (f n)] {a : ℝ} (ha : 0 < a)
    (h : Tendsto (fun n => rate (f n) n) atTop (𝓝 a)) :
    ∀ᶠ n in atTop, Nonempty (f n) := by
  filter_upwards [h.eventually_const_lt ha] with n hn
  by_contra he
  have z : card (f n) = 0 := by
    by_contra hz
    exact he (Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hz))
  simp [rate,z] at hn

omit [Fintype V] [Nonempty V] in
private theorem cost_limit (F : Functional K V) (i j k l u v : V)
    {x y r : ℕ → ℝ} {a b c : ℝ} (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) (hr : Tendsto r atTop (𝓝 c)) :
    Tendsto (fun n => cost F i j k l u v (x n) (y n) (r n))
      atTop (𝓝 (cost F i j k l u v a b c)) :=
  ((hx.const_mul _).add (hy.const_mul _)).add (hr.const_mul _)

theorem limiting (F : Functional K V) (i j k l p q r s : V)
    (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hl : -(t^2 + u^2) < δ) (hr : δ < t^2 + u^2) :
    F.dist i j * t + F.dist k l * u ≤
      max (cost F i j k l p q t u (√(t^2 + u^2 + δ)))
          (cost F i j l k r s t u (√(t^2 + u^2 - δ))) := by
  obtain ⟨H,E,d,_,hx,hy,hp,hm⟩ := exists_scaled_dimensions t u δ ht hu hl hr
  have a : Tendsto (fun n => rate (Label (H n)) n) atTop (𝓝 t) := hx
  have b : Tendsto (fun n => rate ↥(states (E n : ℤ)) n) atTop (𝓝 u) := by
    simpa only [rate, Fintype.card_coe] using hy
  have c : Tendsto (fun n => rate (Channel (H n) (PlusStates (H n) (E n) (d n))) n)
      atTop (𝓝 (√(t^2 + u^2 + δ))) := by
    simpa only [rate, card_channel, PlusStates, Fintype.card_coe] using hp
  have e : Tendsto (fun n => rate (Channel (H n) (MinusStates (H n) (E n) (d n))) n)
      atTop (𝓝 (√(t^2 + u^2 - δ))) := by
    simpa only [rate, card_channel, MinusStates, Fintype.card_coe] using hm
  have z : Tendsto (fun n : ℕ => F.ghzRate id / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lhs := (a.const_mul (F.dist i j)).add (b.const_mul (F.dist k l))
  have rhs := ((cost_limit F i j k l p q a b c).max (cost_limit F i j l k r s a b e)).add z
  rw [add_zero] at rhs
  apply le_of_tendsto_of_tendsto lhs rhs
  filter_upwards [eventually_gt_atTop (0 : ℕ), positive ht a, positive hu b,
    positive (sqrt_pos.2 (by linarith : 0 < t^2+u^2+δ)) c,
    positive (sqrt_pos.2 (by linarith : 0 < t^2+u^2-δ)) e] with n hn hX hY hP hM
  exact scaled F i j k l p q r s (H n) (E n) (d n) n hn

end V88.Crossing
