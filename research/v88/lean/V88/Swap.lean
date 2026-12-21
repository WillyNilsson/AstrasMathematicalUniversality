import V88.Minimum
import V88.Degree

/-! Rotating the cheap vector can preserve both individual thresholds
while changing the product threshold by an exponential factor. -/

open Finset

namespace V88.Slope

def swapped (m : ℕ) (tag : Bool) : Point := if tag then (m,1) else (1,m)

theorem one (m : ℕ) (hm : 1 ≤ m) (t : Bool) :
    Attains (swapped m) (if t then 1 else 0) (if t then 0 else 1) 1 m := by
  let f := if t then (m : ℤ) • snd - fst else snd - (m : ℤ) • fst
  have eq (v) : f v =
      if t then m * (v ()).2 - (v ()).1 else (v ()).2 - m * (v ()).1 := by
    cases t <;> simp [f, first, second]
  refine ⟨Unit, inferInstance, fun _ => t, f, ?_, ?_, ?_, ?_, ?_⟩
  · cases t <;> simp [count]
  · cases t <;> simp [count]
  · intro v hv
    have same : v () = swapped m t := by
      by_contra h
      simp [changed, h] at hv
    rw [eq, same]
    cases t <;> simp [swapped]
  · rw [eq]
    cases t <;> simp [unit]
    omega
  · intro v hv
    rw [eq]
    rcases hv () with h | h <;> cases t <;> simp [h, unit, side, hm]

theorem opposite (m : ℕ) : Attains (swapped m) 1 1 1 1 := by
  let t : Unit ⊕ Unit → Bool := Sum.elim (fun _ => true) (fun _ => false)
  let f := join snd snd - join fst fst
  have eq (v) : f v =
      (v (.inl ())).2 * (v (.inr ())).2 - (v (.inl ())).1 * (v (.inr ())).1 := by
    simp [f, join_apply, first, second]
  refine ⟨Unit ⊕ Unit, inferInstance, t, f, ?_, ?_, ?_, ?_, ?_⟩
  · unfold count
    rw [Fintype.sum_sum_type]
    simp [t]
  · unfold count
    rw [Fintype.sum_sum_type]
    simp [t]
  · intro v hv
    have same (i) : v i = swapped m (t i) := by
      by_contra h
      have one : 1 ≤ changed (fun i => swapped m (t i)) v := by
        unfold changed
        convert single_le_sum (f := fun i =>
          if v i = swapped m (t i) then 0 else (1 : ℕ))
          (fun _ _ => Nat.zero_le _) (mem_univ i) using 1
        simp [h]
      exact one.not_gt hv
    rw [eq, same, same (.inr ())]
    simp [t, swapped]
  · simp [eq, unit]
  · intro v hv
    rw [eq]
    rcases hv (.inl ()) with h | h <;> rcases hv (.inr ()) with g | g <;>
      simp [h, g, unit, side]

variable {ι : Type} [Fintype ι]

theorem swap_lower (tag : ι → Bool) (m p L : ℕ) (hm : 1 ≤ m)
    (ratio : count tag false ≤ count tag true ∨ count tag false ≤ p)
    (h : L ∈ heights (swapped m) tag p) :
    minimum m m (count tag true) (count tag false) p ≤ L := by
  classical
  obtain ⟨f, kill, ne, bound⟩ := h
  let u := fun i => if tag i then side else unit
  let v := fun i => if tag i then unit else side
  have gen : (m : ℤ) • u + v = fun i => swapped m (tag i) := by
    funext i
    ext <;> cases h : tag i <;> simp [u, v, side, unit, swapped, h]
  rw [← gen] at kill
  let S : Set (Finset ι) := {s | f (s.piecewise u v) ≠ 0}
  let T : Finset ι := {i | tag i = false}
  have start : T ∈ S := by
    have eq : T.piecewise u v = fun _ => unit := by
      funext i
      cases h : tag i <;> simp [T, u, v, h]
    exact (show f (T.piecewise u v) ≠ 0 by rw [eq]; exact ne)
  obtain ⟨s, hs, small⟩ := S.exists_min_image card (Set.toFinite _) ⟨_, start⟩
  have size := small T start
  change #s ≤ #{i | tag i = false} at size
  rw [← count_filter] at size
  have lim := degree f u v (m := (m : ℤ)) (by omega) p kill s hs (by
    intro w lt
    by_contra hn
    exact (card_lt_card lt).not_ge (small w hn))
  have exp : (p - count tag false) + (p - count tag true) ≤ p - #s := by
    have total := count_total tag
    omega
  have step : m ^ (p - #s) ≤ (f (s.piecewise u v)).natAbs := by
    have div := coefficient f u v (m : ℤ) p kill s
    rw [← Int.natCast_pow] at div
    simpa only [Int.natAbs_natCast] using Int.natAbs_le_of_dvd_ne_zero div hs
  rw [minimum, ← pow_add]
  refine le_trans (Nat.pow_le_pow_right hm exp) (step.trans (bound _ ?_))
  intro i
  by_cases hi : i ∈ s <;> cases h : tag i <;> simp [hi, u, v, h]

theorem swap_least (tag : ι → Bool) (m p : ℕ) (hm : 1 ≤ m) (hp : p ≤ Fintype.card ι)
    (ratio : count tag false ≤ count tag true ∨ count tag false ≤ p) :
    IsLeast (heights (swapped m) tag p)
      (m ^ (p - count tag false) * m ^ (p - count tag true)) := by
  have build' := build (a := count tag true) (b := count tag false)
    (one m hm true) (one m hm false) (opposite m) (p := p) (by rwa [count_total])
  exact ⟨attain_layout tag build', fun {L} h => swap_lower tag m p L hm ratio h⟩

end V88.Slope
