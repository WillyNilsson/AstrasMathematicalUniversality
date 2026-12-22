import V88.QuadCombine
import V88.TileBoard

/-! Products of differently decorated leaves, grouped by the two
counts. The representation is valid before any contraction. -/
namespace V88.GridPrice
open Finset Tile
noncomputable section

attribute [local instance] Tile.blockFin
variable {W I A : Type} [CommRing A]

def total (l : W → Tag) : (h : ℕ) → Block W h → Tag
  | 0 => l
  | h+1 => marks (total l h) (total l h)

def run : (h : ℕ) → Block (W → I → A) h → Block W h → Block I h → A
  | 0 => fun f => f
  | h+1 => fun f p => join (run h f.1 p.1) (run h f.2 p.2)

variable [Fintype W]

def terms (l : W → Tag) (h : ℕ) (f : Block (W → I → A) h) (t : Tag) :=
  group (total l h) (run h f) t

theorem conv (l : W → Tag) (h : ℕ) (f : Block (W → I → A) (h+1)) (t : Tag) :
    terms l (h+1) f t = ∑ s ∈ splits t,
      join (terms l h f.1 (fst s)) (terms l h f.2 (snd s)) :=
  combine (total l h) (total l h) (run h f.1) (run h f.2) t

omit [Fintype W] in
theorem fits (l : W → Tag) {L : ℕ} (size : ∀ w, l w ∈ box L)
    (h : ℕ) (w : Block W h) : total l h w ∈ box (2^h*L) := by
  induction h with
  | zero => simpa [total] using size w
  | succ h ih =>
    obtain ⟨x,y⟩ := mem_box.mp (ih w.1)
    obtain ⟨v,u⟩ := mem_box.mp (ih w.2)
    rw [mem_box,pow_succ,mul_two,add_mul]
    exact ⟨add_le_add x v,add_le_add y u⟩

theorem vanished (l : W → Tag) {L : ℕ} (size : ∀ w, l w ∈ box L)
    (h : ℕ) (f : Block (W → I → A) h) {t : Tag} (ht : t ∉ box (2^h*L)) :
    terms l h f t = 0 := by
  funext i
  apply sum_eq_zero
  intro w _
  exact ite_eq_right (show total l h w ≠ t by
    rintro rfl
    exact ht (fits l size h w))

end
end V88.GridPrice
