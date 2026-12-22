import V88.QuadLeaf

/-! Uniform estimate on the exact retained array, before the boundary
wires are attached. A log-pressure loss is paid on every occurrence. -/
namespace V88.GridPrice
open Finset Tile Real ReverseCut
noncomputable section

attribute [local instance] Tile.blockFin
variable {I A : Type} [CommRing A] {L : ℕ} {c : ℝ}

def checks (P : Rule I A L c) (p : Fin 3 → ℝ) (w W : ℝ) :
    (h : ℕ) → Block (Words L → I → A) h → Prop
  | 0 => fun f => ∀ t, group tag f t ≠ 0 →
    exp ((P.cost 0 (group tag f t) - L*w)/W) ≤ portion L p t
  | h+1 => fun f => checks P p w W h f.1 ∧ checks P p w W h f.2

theorem all_leaves (P : Rule I A L c) (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i)
    {w W a z y : ℝ} (pos : 0 < W) (test : pressure p z y ≤ exp a)
    (h : ℕ) (f : Block (Words L → I → A) h) (loc : checks P p w W h f) :
    ready P tag (L*w + W*L*a) (-(W*z)) (-(W*y)) h f := by
  induction h with
  | zero => exact fun _ nz => leaf p hp pos test (loc _ nz)
  | succ h ih => exact ⟨ih _ loc.1,ih _ loc.2⟩

theorem retained (P : Rule I A L c) (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i)
    {w W z y u v s : ℝ} (pos : 0 < W) (hz : 0 ≤ z) (hy : y ≤ 0)
    (test : factor p u v z y ≤ exp (-s))
    (k : ℕ) (f : Block (Words L → I → A) (2*k)) (loc : checks P p w W (2*k) f)
    (nz : kept tag L (2*k) u v f ≠ 0) :
    P.cost (2*k) (kept tag L (2*k) u v f) ≤
      (L*(w-W*s)+52*c)*((2:ℝ)^k)^2 := by
  have tilted : pressure p z y ≤ exp (u*z+v*y-s) := by
    unfold factor at test
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _), ← exp_add] at test
    simpa [sub_eq_add_neg] using test
  have ok := all_leaves P p hp pos tilted _ f loc
  have b := neg_nonpos.mpr (mul_nonneg pos.le hz)
  have d := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos pos.le hy)
  refine (root P tag tag_size k f ok u v b d nz).trans_eq ?_
  rw [Nat.mul_comm 2 k,pow_mul]
  ring

end
end V88.GridPrice
