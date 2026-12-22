import V88.ExactSign
import V88.WalshArray

/-! Exact four-site crossing with four arbitrary independently scaled
permutations for each label. No budget enters the bound. -/
namespace V88.ExactSupport
open Finset Relabel
noncomputable section

variable {S : Type} [Fintype S] {r : ℕ}

theorem four_exact (f : S → Label r)
    (h : ∀ i j k l, ∑ s, (f s).act i j k l = target i j k l) :
    2^(2*r) ≤ limit (Fintype.card S) := by
  let t (s : S) := (f s).restrict
  let H (s : S) (x y : Words r) := realW ((t s).p y) ((t s).q x)
  have hs (s : S) (x y : Words r) : H s x y = 1 ∨ H s x y = -1 := by
    rcases signW ((t s).p y) ((t s).q x) with e|e <;> simp [H,realW,e]
  have ho (s : S) (i j : Words r) : ∑ y, H s i y * H s j y =
      if i = j then (Fintype.card (Words r) : ℝ) else 0 := by
    unfold H
    rw [orthogonal]
    simp
  rw [two_mul,pow_add,← size_words]
  apply signs H hs ho (fun x s => (t s).b x) (fun y s => (t s).a y)
  intro x y
  calc
    _ = ∑ s, (f s).act y y x x := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← read]
      change realW _ _ * ((t s).b x * (t s).a y) = (t s).entry y x
      unfold Weighted.entry
      ring
    _ = 1 := by simp [h,target]

end
end V88.ExactSupport
