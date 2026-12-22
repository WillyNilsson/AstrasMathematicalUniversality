import V88.ShortGap

/-! Separate large subsets have small multiples of a common row.
Test integer dependencies among their real-linear readings. -/
namespace V88.Short
open Finset
noncomputable section

variable {X G I : Type} [Fintype X] [AddCommGroup G]
  {u : X → G} {S T : Finset X} {d R : ℕ} {x : X} {M e C : ℝ}

theorem carry (h : Rich u d R S) (hx : x ∈ S) (ht : T ⊆ S) (hsize : S.card ≤ d*T.card)
    (he : 0 ≤ e) (l : G →+ ℝ)
    (hs : ∀ i ∈ T, ∃ (z : ℤ) (w : ℝ), |w| ≤ e ∧ l (u i) = M*z+w) :
    ∃ (q : ℕ) (z : ℤ) (w : ℝ), 0 < q ∧ q ≤ R ∧ |w| ≤ R*e ∧
      (q:ℝ)*l (u x) = M*z+w := by
  obtain ⟨q,hq,hqr,hm⟩ := h T ht hsize x hx
  obtain ⟨a,⟨ha,hb⟩,hc⟩ := (mem u).mp hm
  have hh (i : X) : ∃ (z : ℤ) (w : ℝ), |w| ≤ e ∧
      (a i:ℝ)*l (u i) = M*((a i:ℝ)*z)+(a i:ℝ)*w := by
    by_cases hi : i ∈ T
    · obtain ⟨z,w,hw,hl⟩ := hs i hi
      refine ⟨z,w,hw,?_⟩
      rw [hl]
      ring
    · exact ⟨0,0,by simpa using he,by simp [ha i hi]⟩
  choose z w hw hq' using hh
  refine ⟨q,∑ i, a i * z i,∑ i, (a i:ℝ)*w i,hq,hqr,?_,?_⟩
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i, |(a i:ℝ)| * e := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hw i) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ he
        exact_mod_cast hb
  · have hl := congrArg l hc
    simp only [map_sum,map_zsmul,zsmul_eq_mul,Int.cast_natCast] at hl
    rw [← hl]
    simp only [hq',Finset.sum_add_distrib,Int.cast_sum,Int.cast_mul,Finset.mul_sum]

variable [Fintype I]

theorem common (h : Rich u d R S) (hx : x ∈ S) (T : I → Finset X)
    (ht : ∀ i, T i ⊆ S) (hsize : ∀ i, S.card ≤ d*(T i).card)
    (l : I → G →+ ℝ)
    (he : 0 ≤ e) (hC : 1 ≤ C) (he' : C*(R*e) ≤ 1/2)
    (hM : 2*C*↑(R^Fintype.card I : ℕ) ≤ M)
    (hs : ∀ i, ∀ j ∈ T i, ∃ (z : ℤ) (w : ℝ), |w| ≤ e ∧ l i (u j) = M*z+w)
    (a : I → ℤ) (ha : (∑ i, |(a i:ℝ)|) ≤ C)
    (hc : ∑ i, (a i:ℝ) * (1-l i (u x)) = 0) : ∑ i, a i = 0 := by
  choose q z w hpos hr hw heq using fun i => carry h hx (ht i) (hsize i) he (l i) (hs i)
  have hp : ∏ i, q i ≤ R^Fintype.card I := by
    simpa only [Finset.card_univ] using Finset.prod_le_pow_card univ q R (fun i _ => hr i)
  refine eliminate (M := M) hC (by positivity) he' a z (fun i => 1-l i (u x)) w q hpos ?_ ha hc ?_ hw
  · apply le_trans _ hM
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast hp
  · intro i
    rw [sub_sub_cancel]
    exact heq i

end
end V88.Short
