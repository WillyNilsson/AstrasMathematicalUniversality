import V88.TileHouse

/-! Count the internal labels and bound every output coefficient at
any absolute value. No global bound on products of local prices enters. -/
namespace V88.Tile
open Finset
noncomputable section

def internal : ℕ → ℕ
  | 0 => 0
  | k+1 => 4*internal k + 4*2^k

theorem internal_count (k : ℕ) :
    internal k + 2*2^k = 2*(2^k)^2 := by
  induction k with
  | zero => norm_num [internal]
  | succ k ih =>
    rw [internal,pow_succ]
    nlinarith only [ih]

theorem Frame.step_states {I X Y : Type} (p : Frame I X Y) [Fintype X] :
    Fintype.card p.step.S = Fintype.card X * (Fintype.card p.S)^2 := by
  change Fintype.card (X × p.S × p.S) = _
  rw [Fintype.card_prod,Fintype.card_prod,sq]

attribute [local instance] blockFin

variable {Q A : Type} [Fintype Q] [CommRing A]

theorem states (k : ℕ) :
    Fintype.card (square Q k).S = (Fintype.card Q)^(internal k) := by
  induction k with
  | zero =>
    change Fintype.card Unit = _
    simp [internal]
  | succ k ih =>
    rw [square,Frame.step_states,Frame.step_states,Fintype.card_prod,strands,ih,internal]
    rw [pow_add,mul_comm 4 (internal k),pow_mul,mul_comm 4 (2^k),pow_mul]
    ring

theorem boundary_house (α : AbsoluteValue A ℝ) (U E : Ends Q Q → A) {M : ℝ}
    (hy : ∀ i, α (U i)+α (E i) ≤ M)
    (k j : ℕ) (o : Ends (Block Q k) (Block Q k)) :
    α ((square Q k).read (cut U E (2*k) j) o) ≤
      (Fintype.card Q:ℝ)^(internal k)*M^((2^k)^2) := by
  rw [Frame.read]
  refine le_trans (α.sum_le _ _) (le_trans
    (sum_le_sum (fun i _ => house α U E hy (2*k) j ((square Q k).feed o i))) ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,states,Nat.cast_pow,
    show 2^(2*k) = (2^k)^2 by rw [mul_comm,pow_mul]]

end
end V88.Tile
