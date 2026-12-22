import V88.WireCompact

/-! On a compact space pointwise existence of arbitrarily cheap
initial averages implies uniform control for all long averages. -/
namespace V88.Move
open Finset
noncomputable section

variable {G X : Type*} [AddCommMonoid G] [AddAction G X]

def line (g : G) (f : X → ℝ) (n : ℕ) (x : X) :=
  ∑ i ∈ range n, f ((i • g) +ᵥ x)

def Cheap (g : G) (f : X → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ x : X, ∃ n : ℕ, line g f n x < n*ε

theorem concat (g : G) (f : X → ℝ) (n m : ℕ) (x : X) :
    line g f (n+m) x = line g f n x + line g f m ((n • g) +ᵥ x) := by
  unfold line
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [add_nsmul,add_comm (n • g),add_vadd]

variable {f : X → ℝ} {g : G}

theorem long_line (nn : ∀ x, 0 ≤ f x) {N : ℕ} {e : ℝ} (p : 0 < e)
    (test : ∀ x, ∃ n ≤ N, line g f n x < n*e) (m : ℕ) (x : X) :
    line g f m x ≤ ((m:ℝ)+N)*e := by
  induction m using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    obtain ⟨n,hN,hn⟩ := test x
    have pos : 0 < n := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h] at hn
      simp [line] at hn
    rcases le_or_gt m n with small|large
    · have h : line g f m x ≤ line g f n x :=
        sum_le_sum_of_subset_of_nonneg (range_mono small) (fun _ _ _ => nn _)
      refine le_trans (h.trans hn.le) (mul_le_mul_of_nonneg_right ?_ p.le)
      exact (show (n:ℝ) ≤ N by exact_mod_cast hN).trans (le_add_of_nonneg_left (by positivity))
    · have a := ih (m-n) (by omega) ((n • g) +ᵥ x)
      rw [Nat.cast_sub large.le] at a
      have b := concat g f n (m-n) x
      rw [Nat.add_sub_of_le large.le] at b
      linarith only [hn,a,b]

variable [TopologicalSpace X] [CompactSpace X] [ContinuousConstVAdd G X]

theorem uniform (nn : ∀ x, 0 ≤ f x) (fc : Continuous f) (test : Cheap g f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ x, line g f m x ≤ m*ε := by
  let U (n : ℕ) := {x : X | line g f n x < n*(ε/2)}
  have oc (n) : IsOpen (U n) :=
    isOpen_lt (continuous_finsetSum _ (fun i _ =>
      fc.comp (continuous_const_vadd (i • g)))) continuous_const
  have cov : Set.univ ⊆ ⋃ n, U n :=
    fun x _ => Set.mem_iUnion.mpr (test _ (half_pos he) x)
  obtain ⟨s,h⟩ := isCompact_univ.elim_finite_subcover _ oc cov
  obtain ⟨N,hn⟩ := s.exists_le
  have q (x : X) : ∃ n ≤ N, line g f n x < n*(ε/2) := by
    obtain ⟨n,hx⟩ := Set.mem_iUnion.mp (h (Set.mem_univ x))
    obtain ⟨a,b⟩ := Set.mem_iUnion.mp hx
    exact ⟨n,hn n a,b⟩
  refine ⟨N,fun m hm x => (long_line nn (half_pos he) q m x).trans ?_⟩
  have u : (N:ℝ) ≤ m := by exact_mod_cast hm
  linarith only [mul_le_mul_of_nonneg_right u he.le]

end
end V88.Move
