import V88.VolumeDistance

/-! Each row and column factor is a product of two local weights. -/
namespace V88.Volume
open Finset Matrix
noncomputable section

variable {X S : Type} [Fintype X] [DecidableEq X] [Fintype S] {n : ℕ}

def labels (a b : S → X → ℝ) : Matrix X X ℝ :=
  Matrix.of fun i j => ∑ s, a s i * b s j

omit [DecidableEq X] in
theorem label_rank (a b : S → X → ℝ) : (labels a b).rank ≤ Fintype.card S := by
  let L : Matrix X S ℝ := Matrix.of fun i s => a s i
  let R : Matrix S X ℝ := Matrix.of b
  have he : labels a b = L * R := rfl
  rw [he]
  exact (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width

omit [DecidableEq X] [Fintype X] in
theorem label_height (a b : S → X → ℝ) (H d : ℕ) (hm : Fintype.card S ≤ 2^d)
    (ha : ∀ s i, |a s i| ≤ 2^(2*H)) (hb : ∀ s j, |b s j| ≤ 2^(2*H))
    (i j : X) : |labels a b i j| ≤ 2^(d+4*H) := by
  apply (Finset.abs_sum_le_sum_abs (fun s => a s i*b s j) univ).trans
  calc
    _ ≤ ∑ _s : S, (2:ℝ)^(2*H)*2^(2*H) := by
      exact Finset.sum_le_sum fun s _ => by
        rw [abs_mul]
        exact mul_le_mul (ha s i) (hb s j) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,card_univ,← pow_add,
        show 2*H+2*H = 4*H by omega,pow_add _ d]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity)

theorem diagonal_labels (κ : ℤ) (b k H : ℕ)
    (hb : |(κ:ℝ)| ≤ 2^b) (hc : ¬ (2:ℤ)^k ∣ (1-κ)^n)
    (u v : S → Words n → ℝ)
    (hu : ∀ s i, |u s i| ≤ 2^(2*H)) (hv : ∀ s j, |v s j| ≤ 2^(2*H))
    (E : Matrix (Words n) (Words n) ℝ) (Z : Matrix (Words n) (Words n) ℤ)
    (hE : ∀ i j, |E i j| ≤ 1/2^k)
    (he : ∀ i j, (1:ℝ) = power n (factor κ) i j * labels u v i j + 2^k*(Z i j:ℝ) + E i j) :
    2*k*2^n ≤ (2+n+2*(b*n))*2^n + 2*(k+(n+4*H))*Fintype.card S := by
  by_cases hm : Fintype.card S ≤ 2^n
  · have hh := diagonal_cost κ b k (n+4*H) hb hc (labels u v) E Z
      (label_height u v H n hm hu hv) hE he
    exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (label_rank u v)) _)
  · apply le_trans _ (Nat.le_add_left _ _)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)) (le_of_not_ge hm)

theorem distance_labels (d k H : ℕ) (hD : Fintype.card X = 2^d)
    (t : X → X → ℕ) (ht : ∀ i j, t i j < k) (ht0 : ∀ i, t i i = 0)
    (u v : S → X → ℝ)
    (hu : ∀ s i, |u s i| ≤ 2^(2*H)) (hv : ∀ s j, |v s j| ≤ 2^(2*H))
    (E : Matrix X X ℝ) (Z : Matrix X X ℤ) (hE : ∀ i j, |E i j| ≤ 1/2^k)
    (he : ∀ i j, (if i = j then (1:ℝ) else 0) = 2^(t i j) * labels u v i j +
      2^k*(Z i j:ℝ) + E i j) :
    2*k*2^d ≤ (2+d)*2^d + 2*(k+(d+4*H))*Fintype.card S := by
  by_cases hm : Fintype.card S ≤ 2^d
  · have hh := distance_cost d k (d+4*H) hD t ht ht0 (labels u v) E Z
      (label_height u v H d hm hu hv) hE he
    exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (label_rank u v)) _)
  · apply le_trans _ (Nat.le_add_left _ _)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)) (le_of_not_ge hm)

end
end V88.Volume
