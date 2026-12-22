import V88.ShortPack

/-! The integer box caps the number of short sums. -/
namespace V88.Short
open Finset
open scoped Classical
noncomputable section

variable {X I : Type} [Fintype X] [Fintype I] (u : X → I → ℤ)

theorem volume (S : Finset X) (b H : ℕ) (hu : ∀ x i, |u x i| ≤ H) :
    (ball u S b).card ≤ (2*b*H+1)^Fintype.card I := by
  let L : Finset ℤ := Icc (-((b*H:ℕ):ℤ)) ((b*H:ℕ):ℤ)
  have he : L.card = 2*b*H+1 := by
    unfold L
    rw [Int.card_Icc,Nat.mul_assoc]
    omega
  have hh : ball u S b ⊆ Fintype.piFinset (fun _ : I => L) := by
    intro g hg
    obtain ⟨a,ha,rfl⟩ := (mem u).mp hg
    apply Fintype.mem_piFinset.mpr
    intro i
    unfold L
    rw [mem_Icc,← abs_le,Finset.sum_apply,Nat.cast_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ x, |a x| * (H:ℤ) := by
        apply Finset.sum_le_sum
        intro x _
        rw [Pi.smul_apply,zsmul_eq_mul,abs_mul]
        exact mul_le_mul_of_nonneg_left (hu x i) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right ha.2 (Int.natCast_nonneg _)
  have h := Finset.card_le_card hh
  simpa only [Fintype.card_piFinset,he,prod_const,card_univ] using h

theorem box_select (d R a k H : ℕ) (hd : 0 < d) (hR : 2^k*a ≤ R)
    (hu : ∀ x i, |u x i| ≤ H) (hX : Nonempty X)
    (hc : (2*(2^k*a)*H+1)^Fintype.card I < a^k) :
    ∃ T : Finset X, T.Nonempty ∧ Fintype.card X ≤ d^k*T.card ∧ Rich u d R T := by
  obtain ⟨T,_,ht,hcard,hr⟩ := select u d R a k hd hR univ univ_nonempty
    ((volume u _ _ _ hu).trans_lt hc)
  exact ⟨T,ht,by simpa using hcard,hr⟩

end
end V88.Short
