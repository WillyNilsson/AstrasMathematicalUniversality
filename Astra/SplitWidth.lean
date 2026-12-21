module

public import Astra.SplitScale

/-!
# Width and price of the partially projected coloring

Use an input of dyadic size B. Let X be the desired number of input
blocks. Choose q just below X and retain g = floor(B/q) auxiliary
symbols, obtaining q²g colors.
-/
@[expose] public section

namespace Astra.Hamming.Split
open Finset
open scoped Classical
noncomputable section

variable {b n m u q s z p h t v w j x X B g M : ℕ}

theorem shape (big : 128 ≤ x) (mp : 0 < m) (low : 16*x^9*(m*x^7) ≤ n) :
    ∃ b X, 8*x^9 ≤ 2^b ∧ x^7 ≤ X ∧ X < 2*x^7 ∧
      m*(2^b*X) ≤ n ∧ n+1 ≤ m*2^b*(X+1) := by
  have xp : 0 < x := by omega
  have vp : 0 < m*x^7 := by positivity
  have bound := (Nat.le_div_iff_mul_le vp).mpr low
  let b := Nat.log 2 (n/(m*x^7))
  obtain ⟨le,lt⟩ := dyadic (n/(m*x^7)) (lt_of_lt_of_le (by positivity) bound)
  have sz : 8*x^9 ≤ 2^b := by unfold b;omega
  have bp : 0 < m*2^b := by positivity
  have f : 2^b*(m*x^7) ≤ n := (Nat.le_div_iff_mul_le vp).mp le
  have g : n < 2*2^b*(m*x^7) := (Nat.div_lt_iff_lt_mul vp).mp lt
  refine ⟨b,n/(m*2^b),sz,(Nat.le_div_iff_mul_le bp).mpr ?_,
    (Nat.div_lt_iff_lt_mul bp).mpr ?_,?_,?_⟩
  · linarith only [f]
  · linarith only [g]
  · rw [←mul_assoc,mul_comm (m*2^b)]
    exact Nat.div_mul_le_self _ _
  · rw [mul_comm (m*2^b)]
    exact (Nat.div_lt_iff_lt_mul bp).mp (Nat.lt_succ_self _)

theorem residue (big : 128 ≤ x) (width : 8*x^9 ≤ B)
    (low : x^7 ≤ 2*q) (up : q ≤ 2*x^7) :
    ∃ g, 0 < g ∧ q*g ≤ B ∧ x^2*B ≤ (x^2+1)*(q*g) ∧
      2*x^2*(4*x^2)^5 ≤ q^2*g := by
  have xp : 0 < x := by omega
  have qp : 0 < q := by have : 0 < x^7 := by positivity
                        omega
  have z : 1 ≤ x^2 := Nat.one_le_pow _ _ xp
  have room : 2*x^2*q ≤ B := by
    linarith only [Nat.mul_le_mul_left (x^2) up,width,Nat.zero_le B]
  have two : 2*q ≤ B := by linarith only [Nat.mul_le_mul_right q z,room]
  let g := B/q
  have hi : B < (g+1)*q := (Nat.div_lt_iff_lt_mul qp).mp (Nat.lt_succ_self _)
  have lower : x^2*q ≤ q*g := by linarith only [hi,room,Nat.mul_le_mul_right q z]
  have count : 2*(q*g) ≥ B := by linarith only [hi,two]
  refine ⟨g,Nat.div_pos (by omega) qp,Nat.mul_div_le _ _,?_,?_⟩
  · linarith only [Nat.mul_le_mul_left (x^2) hi.le,lower]
  · have cmp : 1024 ≤ x^4 := (by decide : 1024 ≤ 128^4).trans (Nat.pow_le_pow_left big 4)
    linarith only [Nat.mul_le_mul low (width.trans count),Nat.mul_le_mul_right (x^12) cmp]

theorem joinCost (big : 128 ≤ x) (lo : n+1 ≤ m*B*(X+1))
    (seed : x^2*m ≤ (x^2+1)*M)
    (side : x^2*B ≤ (x^2+1)*(q*g)) (block : x^2*(X+1) ≤ (x^2+36)*q) :
    x^2*(n+1) ≤ (x^2+45)*(M*(q^2*g)) := by
  let z := x^2
  have zp : 128 ≤ z := (by decide : 128 ≤ 128^2).trans (Nat.pow_le_pow_left big 2)
  have gain : (z+1)*(z+1)*(z+36) ≤ z^2*(z+45) := by nlinarith
  have xp : 0 < x := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (x^2)^2 by positivity)
  unfold z at gain
  linarith only [Nat.mul_le_mul_left ((x^2)^3) lo,Nat.mul_le_mul (Nat.mul_le_mul seed side) block,
    Nat.mul_le_mul_right (M*(q^2*g)) gain]

theorem flexWidth (big : 128 ≤ x) (dense : Dense x) (mp : 0 < m)
    (seed : x^2*m ≤ (x^2+1)*M) (low : 16*x^9*(m*x^7) ≤ n) :
    ∃ w t, Supply w t ∧ m*w ≤ n ∧ 2*x^2*(4*x^2)^5 ≤ t ∧
      x^2*(n+1) ≤ (x^2+45)*(M*t) := by
  obtain ⟨b,X,wide,lower,upper,fit,lo⟩ := shape big mp low
  obtain ⟨q,h,line,le,up,half,block⟩ := firstAlphabet big dense lower upper
  obtain ⟨g,gp,small,side,en⟩ := residue big wide half (up.trans upper.le)
  have bp : 0 < 2^b := by positivity
  have src := (binarySupply b).byLines bp gp small line
  refine ⟨_,_,src,?_,en,joinCost big lo seed side block⟩
  have e : (2^b-1)*h+1 ≤ 2^b*h := by
    have eq := Nat.sub_add_cancel bp
    linarith only [Nat.mul_le_mul_right h eq.le,line.pos]
  exact (Nat.mul_le_mul_left _ (e.trans (Nat.mul_le_mul_left _ le))).trans fit

theorem colorWidth (big : 128 ≤ x) (dense : Dense x) (mp : 0 < m) (ms : m ≤ 7*x^4)
    (seed : x^2*m ≤ (x^2+1)*M) (large : 128*x^20 ≤ n) :
    ∃ w t, Supply w t ∧ m*w ≤ n ∧ 2*x^2*(4*x^2)^5 ≤ t ∧
      x^2*(n+1) ≤ (x^2+45)*(M*t) := by
  have low : 16*x^9*(m*x^7) ≤ n := by
    have e : 16*x^9*(7*x^4*x^7) ≤ 128*x^20 := by
      linarith only [Nat.zero_le (x^20)]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ms)).trans (e.trans large)
  exact flexWidth big dense mp seed low

end
end Astra.Hamming.Split
