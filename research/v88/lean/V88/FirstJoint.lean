import V88.FirstResidue

/-! The exact circuit identity before choosing the common gauges. -/
namespace V88.ReverseCut
open Finset
noncomputable section

variable {X A B : Type} [Fintype X] [Fintype A] [AddCommGroup A] [Fintype B] [DecidableEq B]
  [DecidableEq A] {n : ℕ} (e : Fin n → Route X A B)
  {T : Fin 3 → Box A} (h : Valid T) (c : Fin n → Choice A) (v : X → ℤ)

def off (e : Fin n → Route X A B) (T : Fin 3 → Box A) (c : Fin n → Choice A)
    (v : X → ℤ) (x : X) (w : Fin n → Fin 3) :=
  run n e (T ∘ w) c (fun j => (v j : ℝ)) x

include h
theorem all (x : X) : (∑ w, off e T c v x w) = (v x : ℝ) := by
  have t := congrFun (exact_run n e c (fun j => (v j : ℝ))) x
  rw [← t,path]
  simp only [off,path (X := X)]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← sum_mul]
  congr 1
  have eq (i : Fin n) : atPath e c x z i eye = ∑ j : Fin 3, tally T e c x z i j := by
    obtain ⟨_,_,_,_,_,he⟩ := local_data h (e i) (c i) (leg x z i.castSucc) (z i)
    rw [Fin.sum_univ_three]
    exact he
  change _ = ∏ i, atPath e c x z i eye
  simp_rw [eq]
  rw [Fintype.prod_sum]
  rfl

theorem integer (x : X) (b : ℕ) :
    Multiple b (∑ w, if b ≤ count w 2 then off e T c v x w else 0) := by
  simp only [off,path]
  have rewrite (w : Fin n → Fin 3) :
      (if b ≤ count w 2 then
        ∑ z : Fin n → X, part (tally T e c x z) w * (v (leg x z (Fin.last n)) : ℝ) else 0) =
      ∑ z, (if b ≤ count w 2 then part (tally T e c x z) w else 0) *
        (v (leg x z (Fin.last n)) : ℝ) := by
    split_ifs <;> simp
  change Multiple b (∑ w, if b ≤ count w 2 then
    ∑ z : Fin n → X, part (tally T e c x z) w * (v (leg x z (Fin.last n)) : ℝ) else 0)
  simp_rw [rewrite]
  rw [sum_comm]
  apply Multiple.sum
  intro z
  rw [← sum_mul]
  obtain ⟨s,hs⟩ := path_high h e c x z b
  exact ⟨s*v (leg x z (Fin.last n)),by rw [hs, Int.cast_mul,mul_assoc]⟩

theorem combine (x : X) (a b : ℝ) :
    ∃ z : ℤ, (v x : ℝ) = (∑ w ∈ many (Fin n) a b, off e T c v x w) +
      (∑ w ∈ few (Fin n) a b, off e T c v x w) + 2^⌈(n:ℝ)*b⌉₊*(z:ℝ) := by
  obtain ⟨z,hz⟩ := integer e h c v x ⌈(n:ℝ)*b⌉₊
  refine ⟨z,?_⟩
  rw [← all e h c v x, ← hz, many, few, sum_filter, sum_filter, ← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  rw [Fintype.card_fin]
  by_cases h2 : (count w 2:ℝ) < (n:ℝ)*b
  · rcases lt_or_ge (count w 0:ℝ) ((n:ℝ)*a) with h'|h'
    · simp [Nat.ceil_le,h2,h2.not_ge,h',h'.not_ge]
    · simp [Nat.ceil_le,h2,h2.not_ge,h',h'.not_gt]
  · simp [Nat.ceil_le,h2,le_of_not_gt h2]

end
end V88.ReverseCut
