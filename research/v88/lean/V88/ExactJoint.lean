import V88.ExactMonomials

/-! Dimension bound with arbitrary row and column multipliers, provided
only the finite pattern systems at the diagonal have bounded solutions. -/
namespace V88.ExactSupport
open Finset MvPolynomial
open scoped Classical
noncomputable section

variable {Y S P : Type} [Fintype Y] [Nonempty Y] [DecidableEq Y] [Fintype S] [Fintype P]

theorem joint (r : P → S → ℝ) (p : Y → Y → P) (a b : Y → S → ℝ)
    (ho : ∀ s i j, ∑ y, r (p i y) s * r (p j y) s =
      if i = j then (Fintype.card Y : ℝ) else 0)
    (he : ∀ x y, test (a x) (b y) (r (p x y)) = 1)
    (C : ℝ) (hn : 0 ≤ C)
    (hc : ∀ y, ∃ c : S → ℝ, (∀ s, |c s| ≤ C) ∧
      ∀ j, test (a y) (b y) (r j) = 1 → (∑ s, r j s * c s) = 1) :
    (Fintype.card Y : ℝ) ≤
      (Fintype.card S * (↑((2*Fintype.card P)^Fintype.card S : ℕ) : ℝ) * C)^2 := by
  let g (y : Y) := mask (a y) (b y) r
  let F (x y : Y) := eval (a x) (g y)
  have hg (y : Y) (i : S) : degreeOf i (g y) < 2 * Fintype.card P :=
    mask_degree _ _ _ _ (he y y) i
  obtain ⟨t,ht,hex⟩ := expand g _ hg
  choose c hsize hval using hc
  have hh (x y : Y) (hx : F x y ≠ 0) : ∑ s, r (p x y) s * c y s = 1 :=
    hval y _ (transfer _ _ _ _ _ (he x y) hx)
  apply (read_bound t (fun k x => ∏ i, a x i ^ k i) (fun k y => (g y).coeff k)
    F (fun _ _ => positive_entry _ _ _ _) (fun _ => diagonal _ _ _)
    (fun x y => hex (a x) y) (fun s i j => r (p i j) s) ho
    (fun s y => c y s) C (fun s y => hsize y s) hh).trans
  gcongr

end
end V88.ExactSupport
