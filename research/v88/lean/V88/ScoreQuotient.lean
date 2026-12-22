import V88.BestScore
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! The two regimes of the minimum. The quotient map forgets exactly
what can be produced at or below the threshold. -/
namespace V88.Charges

variable {ι G E : Type} [AddCommGroup G] [AddCommGroup E]
    (c : ℕ) (g : ι → G) (w : ι → ℕ)

theorem low_iff (hg : covers g) (x : G) {t : ℕ} (ht : t ≤ c) :
    level c g w x ≤ t ↔
      ∃ l : List ι, (l.map g).sum = x ∧ ∀ i ∈ l, w i ≤ t := by
  constructor
  · intro h
    obtain ⟨l,e,hk⟩ := attain c g w hg x
    exact ⟨l,e,(affordable c w l ht).mp (hk.trans_le h)⟩
  rintro ⟨l,rfl,h⟩
  exact (upper c g w l).trans ((affordable c w l ht).mpr h)

theorem project (q : G →+ E) (l : List ι) :
    (l.map (q ∘ g)).sum = q (l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih]

theorem descend (hg : covers g) {q : G →+ E} (h : Function.Surjective q) :
    covers (q ∘ g) := by
  intro x
  obtain ⟨y,rfl⟩ := h x
  obtain ⟨l,rfl⟩ := hg y
  exact ⟨l,project g q l⟩

theorem down (t : ι → ℕ) (l : List ι) :
    total 0 (fun i => t i - c) l = total c t l - c := by
  simpa using (excess 0 (fun i => t i - c) l).trans
    (by simpa using (excess c t l).symm)

theorem quotient (hg : covers g) {q : G →+ E} (hs : Function.Surjective q)
    (hk : ∀ x, q x = 0 → level c g w x ≤ c) (x : G) :
    level c g w x - c = level 0 (q ∘ g) (fun i => w i - c) (q x) := by
  apply le_antisymm
  · obtain ⟨l,he,hn⟩ := attain 0 _ (fun i => w i - c) (descend g hg hs) (q x)
    rw [project] at he
    have hu := hk (x - (l.map g).sum) (by rw [map_sub, he, sub_self])
    have hv := (law c g w hg).2 (x-(l.map g).sum) (l.map g).sum
    rw [sub_add_cancel] at hv
    have ht := Nat.sub_le_sub_right hv c
    rw [high,Nat.sub_eq_zero_of_le hu,zero_add] at ht
    rw [← hn,down]
    exact ht.trans (Nat.sub_le_sub_right (upper c g w l) c)
  obtain ⟨l,rfl,hl⟩ := attain c g w hg x
  have t := upper 0 (q ∘ g) (fun i => w i - c) l
  rwa [project,down,hl] at t

end V88.Charges
