import V88.CycleProfiles

/-! Extract a single strict list of integer scores. Independence here
is between the families. Within a profile all coordinates are fixed. -/
namespace V88.Cycle
open Set Finset

variable {J I : Type} [Fintype I] [Fintype J] (s : Equiv.Perm J)

theorem separate (K : J → Set (I → ℝ)) (hc : ∀ j, Convex ℝ (K j))
    (hk : ∀ j, IsCompact (K j)) (ne : ∀ j, (K j).Nonempty) :
    (¬ ∃ x : J → I → ℝ, (∀ j, x j ∈ K j) ∧ ∀ j, x j = x (s j)) ↔
      ∃ (w : J × I → ℕ) (M : J → ℝ), (∑ j, M j) < 0 ∧
        ∀ j, ∀ y ∈ K j, score s w j y ≤ M j := by
  let T : Set (J → I → ℝ) := {x | ∀ j, x j ∈ K j}
  have conv : Convex ℝ T := by
    intro x hx y hy a b ha hb eq j
    exact hc j (hx j) (hy j) ha hb eq
  have cmp : IsCompact T := isCompact_pi_infinite hk
  change (¬ ∃ x ∈ T, ∀ j, x j = x (s j)) ↔ _
  rw [← common s conv cmp]
  constructor
  · intro hn
    push Not at hn
    obtain ⟨w,strict⟩ := hn
    have cont (j) : Continuous (score s w j) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
    choose u hu mx using fun j => (hk j).exists_isMaxOn (ne j) (cont j).continuousOn
    exact ⟨w,fun j => score s w j (u j),strict u hu,fun j _ hy => mx j hy⟩
  rintro ⟨w,M,neg,bound⟩ test
  obtain ⟨x,hx,pay⟩ := test w
  exact neg.not_ge (pay.trans (sum_le_sum fun j _ => bound j _ (hx j)))

end V88.Cycle
