module

public import Astra.RowSelection

/-!
# Size needed by the sequential matching argument

When the expected row size is comparable with q, taking a constant
times uq positions suffices for the loss budget. Combining the
exponential estimate with the linear rank bound gives an almost-full
exact shell. Its columns have no auxiliary target positions.
-/
@[expose] public section

namespace Astra.Hamming.Sequential
open Finset Green40Leaders Green40Record Real
open scoped Classical
noncomputable section

variable {m d q r e u P a : ℕ} {Y : Type} [AddCommGroup Y] {c : Fin m → Y}
  {S : Finset (Fin m)} {i : Fin m} {y : Y} {F : Finset (Finset (Fin m))}

def loadFactor (r L : ℕ) := 4*(8*r^2*L+2*r^3)

theorem lossMath {L M R W : ℕ} (size : 0 < m) (pp : 0 < P) (dle : d ≤ r)
    (link : m*R ≤ 2*r*M) (next : m*W=R*d) (room : M ≤ L*(q*P))
    (long : loadFactor r L * u * q ≤ m) :
    4*u*m*(2*R^2/P+q*r*W) ≤ M := by
  let e := 2*R^2/P
  have first : m^2*e ≤ 8*r^2*L*q*M := by
    apply Nat.le_of_mul_le_mul_right _ pp
    have pr : e*P ≤ 2*R^2 := Nat.div_mul_le_self _ _
    linarith only [Nat.mul_le_mul_left (m^2) pr,
      Nat.pow_le_pow_left link 2,Nat.mul_le_mul_left (8*r^2*M) room]
  have second : m^2*(q*r*W) ≤ 2*r^3*q*M := by
    linarith only [congrArg (fun x => m*(q*r)*x) next,
      Nat.mul_le_mul_left (q*r) (Nat.mul_le_mul link dle)]
  apply Nat.le_of_mul_le_mul_left _ size
  change m*(4*u*m*(e+q*r*W)) ≤ m*M
  unfold loadFactor at long
  linarith only [Nat.mul_le_mul_left (4*u) first,Nat.mul_le_mul_left (4*u) second,
    Nat.mul_le_mul_right M long]

theorem penaltyLimit {L : ℕ} (dp : 1 ≤ d) (size : 2*(d+1) ≤ m) (pp : 0 < P)
    (room : m.choose (d+1) ≤ L*(q*P))
    (long : loadFactor (d+1) L * u * q ≤ m) :
    4*u*m*penalty d m q (budget d m P) ≤ m.choose (d+1) := by
  have eq := Nat.choose_succ_right_eq m d
  have rel : m*m.choose d ≤ 2*(d+1)*m.choose (d+1) := by
    have e : m-d+d=m := by omega
    linarith only [Nat.mul_le_mul_right (m.choose d) (show m ≤ 2*(m-d) by omega),eq]
  exact lossMath (by omega) pp (by omega) rel (RFSpread.pair_eq dp (by omega)) room long

theorem enough (up : 1 ≤ u) (pp : 0 < P)
    (loss : 4*u*m*penalty d m q e ≤ m.choose (d+1))
    (low : (u+1)*(q*P) ≤ u*m.choose (d+1)) :
    priceRate u*q + q/(20*(u:ℝ)^2) ≤ decay (priceRate u) (exposure d m q e m P) := by
  have bound := decay_bound (s:=1) up pp (M:=m.choose (d+1)) (q:=q) (by rwa [one_mul])
  rw [Nat.cast_one,one_mul] at bound
  apply bound.trans
  have pu : (0:ℝ)<u := by exact_mod_cast up
  have p : (0:ℝ)<P := by exact_mod_cast pp
  apply mul_le_mul_of_nonneg_right _ (by unfold priceRate;positivity)
  have x : (4:ℝ)*u*m*penalty d m q e ≤ m.choose (d+1) := by exact_mod_cast loss
  unfold avail exposure
  field_simp
  linarith only [x]

theorem matched (Y : Type) [AddCommGroup Y] [Fintype Y] {L : ℕ} (rp : 2 ≤ r) (up : 1 ≤ u)
    (ap : 0 < a) (size : 2*r ≤ m) (low : (u+1)*(q*Fintype.card Y) ≤ u*m.choose r)
    (room : m.choose r ≤ L*(q*Fintype.card Y)) (long : loadFactor r L * u * q ≤ m)
    (high : 2*(a:ℝ) ≤ exp (q/(20*(u:ℝ)^2))) :
    ∃ (c : Fin m → Y) (B : Finset Y) (F : Y → Finset (Finset (Fin m))),
      a*B.card ≤ Fintype.card Y ∧
      ∀ y ∉ B, (F y).card=q ∧ (∀ A ∈ F y, A.card=r ∧ total c A=y ∧
        A ∈ (univ : Finset (Fin m)).powersetCard r) ∧
        (F y : Set (Finset (Fin m))).PairwiseDisjoint id := by
  cases r with
  | zero => omega
  | succ d =>
    have h := penaltyLimit (by omega : 1 ≤ d) size Fintype.card_pos room long
    exact assign Y (by omega : d ≤ m) ap (by unfold priceRate;positivity)
      (enough up Fintype.card_pos h low) high

end
end Astra.Hamming.Sequential
