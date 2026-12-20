/-
Adapted from Guillaume Baud (@Norm90732), Green40.green_40.f_eq_one_for_all.lean.
Apache-2.0. See LICENSE-Baud and NOTICE.md for source and modifications.
-/
module

public import Astra.Expand

@[expose] public section

namespace Astra

namespace Green40Record.RFSpread
open Finset
open scoped Classical
noncomputable section
variable {d j n q Q G R W B : ℕ}
theorem pair_eq (jp : 1 ≤ j) (dp : 1 ≤ d) :
    d*(d-1).choose (j-1) = d.choose j*j := by
  simpa only [Nat.sub_add_cancel jp, Nat.sub_add_cancel dp] using
    Nat.add_one_mul_choose_eq (d-1) (j-1)


theorem few_heads {L : ℕ} (np : 1 ≤ n) (dp : 0 < d)
    (qp : 0 < q) (hp : 0 < Q)
    (big : 2*n^3*L ≤ q) (long : 4*n^2*(L)^2*j^2*q ≤ d)
    (gain : q*Q ≤ n*G) (lim : R ≤ L*(q*Q)) (link : d*W=R*j)
    (loss : G^2 * B ≤ Q^2 * R + 2*G*R*j*W) : n*B ≤ Q := by
  have gp : 0 < G := Nat.pos_of_mul_pos_right
    (show 0 < G*n from by rw [mul_comm]; exact lt_of_lt_of_le (by positivity) gain)
  have h1 : 2*n*Q*R ≤ G^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
    calc
      _ ≤ n^2*(2*n*Q*(L*(q*Q))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lim)
      _ = (2*n^3*L)*(q*Q^2) := by ring
      _ ≤ q*(q*Q^2) := Nat.mul_le_mul_right _ big
      _ = (q*Q)^2 := by ring
      _ ≤ _ := (Nat.pow_le_pow_left gain 2).trans_eq (mul_pow n G 2)
  have h2 : 4*n*R*j*W ≤ Q*G := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n*d by positivity)
    calc
      _ = 4*n^2*R*j*(d*W) := by ring
      _ = 4*n^2*j^2*R^2 := by rw [link];ring
      _ ≤ 4*n^2*j^2*(L*(q*Q))^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lim 2)
      _ = (4*n^2*(L)^2*j^2*q)*(Q*(q*Q)) := by ring
      _ ≤ d*(Q*(n*G)) := Nat.mul_le_mul long (Nat.mul_le_mul_left _ gain)
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*G^2 by positivity)
  calc
    _ = 2*n*(G^2*B) := by ring
    _ ≤ 2*n*(Q^2 * R + 2*G*R*j*W) := Nat.mul_le_mul_left _ loss
    _ = Q*(2*n*Q*R) + G*(4*n*R*j*W) := by ring
    _ ≤ Q*G^2+G*(Q*G) := Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = _ := by ring

theorem choose_field (j n L : ℕ) :
    ∃ a : ℕ, a ≠ 0 ∧ j ≤ 2^a ∧ 2*n^3*L ≤ 2^a ∧ 3*n+1 ≤ 2^a := by
  let a := 2*n^3*L+3*n+j+1
  have := Nat.lt_two_pow_self (n:=a)
  exact ⟨a,by unfold a;omega,by omega,by omega,by omega⟩

theorem gain_le (np : 1 ≤ n) (low : (n+1)*(q*Q) ≤ n*R) :
    q*Q ≤ R ∧ q*Q ≤ n*(R-q*Q) := by
  rw [add_mul,one_mul] at low
  exact ⟨Nat.le_of_mul_le_mul_left (by omega : n*(q*Q) ≤ n*R) np,
    by rw [Nat.mul_sub];omega⟩

end
end Green40Record.RFSpread

namespace Green40Record.RFSpread
open Finset Green40Leaders
open scoped Classical
noncomputable section

/-- A version for arbitrary allowed supports. The total number of all supports
bounds collisions, while the mean uses only the allowed family. -/
theorem spread {I : Type} [Fintype I] (K : Type) [Field K] [Fintype K]
    (Y : Type) [AddCommGroup Y] [Fintype Y] (T : Finset (Finset I))
    {j n L : ℕ} (jp : 1 ≤ j) (np : 1 ≤ n) (dp : 0 < Fintype.card I)
    (large : j ≤ Fintype.card K) (big : 3*n+1 ≤ Fintype.card K)
    (field : 2*n^3*L ≤ Fintype.card K)
    (long : 4*n^2*L^2*j^2*Fintype.card K ≤ Fintype.card I)
    (valid : ∀ A ∈ T, A.card = j)
    (low : (n+1)*(Fintype.card K * Fintype.card Y) ≤ n*T.card)
    (lim : (Fintype.card I).choose j ≤ L*(Fintype.card K*Fintype.card Y))
    (l : ℕ) :
    ∃ w : I × (Fin (2*Fintype.card Y+l) → K) → Y × Ambient l K Y j,
      n*(expanded T w)ᶜ.card ≤ 2*Fintype.card (Y × Ambient l K Y j) := by
  let g := T.card - Fintype.card K * Fintype.card Y
  obtain ⟨room,gain⟩ := gain_le np low
  have eq : Fintype.card K * Fintype.card Y + g = T.card := Nat.add_sub_of_le room
  obtain ⟨u,B,P,bound,ok⟩ := Head.balanced Y T eq
  have sub : T ⊆ (univ : Finset I).powersetCard j :=
    fun A a => mem_powersetCard.mpr ⟨subset_univ _, valid A a⟩
  have cnt := card_le_card sub
  rw [card_powersetCard,card_univ] at cnt
  have cs : Head.crowd T ⊆ Head.crowd ((univ : Finset I).powersetCard j) := by
    rintro ⟨A,C⟩ h
    obtain ⟨a,c,ne,meet⟩ := Head.mem_crowd.mp h
    exact Head.mem_crowd.mpr ⟨sub a, sub c, ne, meet⟩
  have cl := (card_le_card cs).trans (Head.crowd_count I j)
  have few : n*B.card ≤ Fintype.card Y := by
    apply few_heads np dp Fintype.card_pos Fintype.card_pos field long gain lim
      (pair_eq jp dp)
    exact bound.trans (Nat.add_le_add (Nat.mul_le_mul_left _ cnt)
      ((Nat.mul_le_mul_left (2*g) cl).trans_eq (by unfold g; ring)))
  apply place l K jp large big (u:=u) (P:=P) few
  intro y hy
  obtain ⟨sz,subP,dis⟩ := ok y hy
  refine ⟨sz,?_,dis⟩
  intro A ha
  obtain ⟨a,e⟩ := mem_filter.mp (subP ha)
  exact ⟨valid A a,e,a⟩

end
end Green40Record.RFSpread

end Astra
