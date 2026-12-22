import V88.QuadTree

/-! Add any two multipliers for the counts. They can have either sign.
Bounds apply only to nonzero terms. -/
namespace V88.GridPrice
open Finset Tile
noncomputable section

attribute [local instance] Tile.blockFin

structure Rule (I A : Type) [CommRing A] (L : ℕ) (c : ℝ) where
  cost : ∀ h : ℕ, (Block I h → A) → ℝ
  pos : 0 ≤ c
  pair : ∀ h f g, join (h := h) (I := I) f g ≠ 0 →
    cost (h+1) (join f g) ≤ cost h f + cost h g
  add : ∀ h {B : Type} (s : Finset B) (f : B → Block I h → A) {x : ℝ},
    s.card ≤ (2^h*L+1)^2 → (∀ i ∈ s, f i ≠ 0 → cost h (f i) ≤ x) →
    ∑ i ∈ s, f i ≠ 0 → cost h (∑ i ∈ s, f i) ≤ x + c * fee h

def penalty (b d : ℝ) (t : Tag) : ℝ := t.1*b+t.2*d

theorem distribute {s : Split} {t : Tag} (hs : s ∈ splits t) (b d : ℝ) :
    penalty b d (fst s) + penalty b d (snd s) = penalty b d t := by
  rw [← mem_splits.mp hs]
  simp [penalty]
  ring

variable {W I A : Type} [CommRing A] [Fintype W] {L : ℕ} {c : ℝ}

def ready (P : Rule I A L c) (l : W → Tag) (a b d : ℝ) :
    (h : ℕ) → Block (W → I → A) h → Prop
  | 0 => fun f => ∀ t, group l f t ≠ 0 → P.cost 0 (group l f t) ≤ a + penalty b d t
  | h+1 => fun f => ready P l a b d h f.1 ∧ ready P l a b d h f.2

theorem sides {h : ℕ} {f g : Block I h → A} (nz : join f g ≠ 0) : f ≠ 0 ∧ g ≠ 0 := by
  constructor <;> rintro rfl <;> apply nz <;> funext i <;> simp [join]

theorem bound (P : Rule I A L c) (l : W → Tag) {a b d : ℝ}
    (size : ∀ w, l w ∈ box L) (h : ℕ) (f : Block (W → I → A) h)
    (ok : ready P l a b d h f) (t : Tag) (nz : terms l h f t ≠ 0) :
    P.cost h (terms l h f t) ≤ 2^h*a + penalty b d t + c * budget h := by
  induction h generalizing t with
  | zero =>
    rw [budget,pow_zero,one_mul,mul_zero,add_zero]
    exact ok t nz
  | succ h ih =>
    have inside : t ∈ box (2^(h+1)*L) := by
      by_contra ht
      exact nz (vanished l size _ f ht)
    rw [conv] at nz ⊢
    let x := 2^(h+1)*a + penalty b d t + c*(2*budget h)
    refine (P.add _ _ _ (x := x) (few_splits inside) ?_ nz).trans_eq ?_
    · intro s hs n
      obtain ⟨hl,hr⟩ := sides n
      refine (P.pair h _ _ n).trans ((add_le_add (ih _ ok.1 _ hl) (ih _ ok.2 _ hr)).trans ?_)
      unfold x
      rw [pow_succ]
      linarith only [distribute hs b d]
    · unfold x
      rw [budget]
      ring

end
end V88.GridPrice
