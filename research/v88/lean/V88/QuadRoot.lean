import V88.QuadCost

/-! A final test using only the two counts. Disjoint classes sum to
the original retained words, with a fee bounded per leaf. -/
namespace V88.GridPrice
open Finset Tile
noncomputable section

attribute [local instance] Tile.blockFin
variable {W I A : Type} [CommRing A] [Fintype W] {L : ℕ} {c : ℝ}

def selected (n : ℕ) (u v : ℝ) : Finset Tag :=
  (box n).filter (fun t => n*u ≤ t.1 ∧ (t.2:ℝ) < n*v)

def kept (l : W → Tag) (L h : ℕ) (u v : ℝ) (f : Block (W → I → A) h) :=
  ∑ w ∈ univ.filter (fun w => total l h w ∈ selected (2^h*L) u v), run h f w

omit [Fintype W] in
theorem selected_iff (l : W → Tag) (size : ∀ w, l w ∈ box L)
    (h : ℕ) (w : Block W h) (u v : ℝ) :
    total l h w ∈ selected (2^h*L) u v ↔
      (2:ℝ)^h*L*u ≤ (total l h w).1 ∧ ((total l h w).2:ℝ) < (2:ℝ)^h*L*v := by
  simp [selected,fits l size]

theorem root (P : Rule I A L c) (l : W → Tag) {a b d : ℝ}
    (size : ∀ w, l w ∈ box L) (k : ℕ) (f : Block (W → I → A) (2*k))
    (ok : ready P l a b d (2*k) f) (u v : ℝ) (hb : b ≤ 0) (hd : 0 ≤ d)
    (nz : kept l L (2*k) u v f ≠ 0) :
    P.cost (2*k) (kept l L (2*k) u v f) ≤
      (a + L*(u*b+v*d) + 52*c)*2^(2*k) := by
  let n := 2^(2*k)*L
  let s := selected n u v
  have eq : kept l L (2*k) u v f = ∑ t ∈ s, terms l (2*k) f t :=
    (recombine (total l (2*k)) (run (2*k) f) s).symm
  have small : s.card ≤ (n+1)^2 :=
    (card_filter_le _ _).trans_eq (card_box n)
  rw [eq] at nz ⊢
  let x := 2^(2*k)*a+(n:ℝ)*(u*b+v*d)+c*budget (2*k)
  refine (P.add _ _ _ (x := x) small ?_ nz).trans ?_
  · intro t ht nonzero
    obtain ⟨_,i,j⟩ := mem_filter.mp ht
    apply (bound P l size _ f ok t nonzero).trans
    unfold x penalty
    linarith only [mul_le_mul_of_nonpos_right i hb,mul_le_mul_of_nonneg_right j.le hd]
  · unfold x n
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (Tile.total k) P.pos]

end
end V88.GridPrice
