module

public import Astra.RowReserve

/-!
# A finite exact binary template with a quantitative size bound

One linear color map reaches every requested label, including its
current label, by exactly r flips. This holds for every r ≥ 3.
-/
@[expose] public section

namespace Astra.Hamming.Sequential
open Finset Green40Leaders Green40Record Real
open scoped Classical
noncomputable section

variable {m d q r e u P a : ℕ} {Y : Type} [AddCommGroup Y] {c : Fin m → Y}
  {S : Finset (Fin m)} {i : Fin m} {y : Y} {F : Finset (Finset (Fin m))}

variable {t N M H Q : ℕ}

def templateCoeff (r : ℕ) := 1+r*shellCoeff r

def Template (r u t : ℕ) : Prop :=
  ∃ (I G : Type) (_ : Fintype I) (_ : AddCommGroup G) (_ : Fintype G)
    (_ : Module (ZMod 2) G) (w : I → G),
      Generates r w {0} ∅ ∧ 0 < Fintype.card I ∧
      Fintype.card I ≤ 2^(templateCoeff r*t*u^(r^2-1)) ∧
      (u*Fintype.card I)^r ≤ (u+5)^r*(r.factorial*Fintype.card G)

theorem repairCost (up : 1 ≤ u) (amount : u*M ≤ (u+1)*(N*Q))
    (cost : (u*N)^r ≤ (u+2)^r*(r.factorial*H)) :
    (u*M)^r ≤ (u+5)^r*(r.factorial*(H*Q^r)) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < u^r by positivity)
  have bd : (u+1)*(u+2) ≤ u*(u+5) := by nlinarith
  calc
    _ ≤ u^r*((u+1)*(N*Q))^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left amount _)
    _ = ((u+1)^r*Q^r)*(u*N)^r := by simp only [mul_pow];ring
    _ ≤ ((u+1)^r*Q^r)*((u+2)^r*(r.factorial*H)) := Nat.mul_le_mul_left _ cost
    _ = ((u+1)*(u+2))^r*(r.factorial*(H*Q^r)) := by rw [mul_pow];ring
    _ ≤ (u*(u+5))^r*(r.factorial*(H*Q^r)) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bd _)
    _ = _ := by rw [mul_pow,mul_assoc]

theorem repairLength (rp : 1 ≤ r) (up : 1 ≤ u) (tp : 1 ≤ t)
    (amount : u*M ≤ (u+1)*(N*Q))
    (before : N ≤ 2^(shellCoeff r*t*u^(r^2-1))) (lift : Q ≤ N^(r-1)) :
    M ≤ 2^(templateCoeff r*t*u^(r^2-1)) := by
  have b : M ≤ 2*(N*Q) := by
    apply Nat.le_of_mul_le_mul_left _ up
    exact amount.trans (by rw [←mul_assoc u];exact Nat.mul_le_mul_right _ (by omega))
  apply b.trans
  calc
    _ ≤ 2*(N*N^(r-1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lift)
    _ = 2*N^r := by rw [←pow_succ',Nat.sub_add_cancel rp]
    _ ≤ 2^1 * (2^(shellCoeff r*t*u^(r^2-1)))^r :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left before _)
    _ ≤ _ := by
      rw [←pow_mul,←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold templateCoeff
      linarith only [show 1 ≤ t*u^(r^2-1) from Nat.mul_pos tp (Nat.one_le_pow _ _ up)]

theorem template (rp : 3 ≤ r) (up : 1 ≤ u) (tp : 1 ≤ t) (log : u ≤ 2^t) :
    Template r u t := by
  obtain ⟨I,G,_,_,_,_,c,E,gen,big,le,sz,price,miss⟩ := almost rp up tp log
  obtain ⟨a,pos,large,small,pay,cap⟩ := room rp up big
    (miss.trans (Nat.mul_le_mul_left _ sz))
  let K := GaloisField 2 ((r-1)*a)
  let _ : Fintype K := Fintype.ofFinite K
  have ord : Fintype.card K = 2^((r-1)*a) := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 _ pos.ne'
  obtain ⟨β⟩ := Function.Embedding.nonempty_of_card_le (large.trans_eq ord.symm)
  obtain ⟨w,ok⟩ := repaired (by omega : 1 ≤ r) gen β ord
  let J := (I × K) ⊕ Bank E r a
  let N := Fintype.card I
  have amt : u*Fintype.card J ≤ (u+1)*(N*Fintype.card K) := by
    unfold J N
    rw [Fintype.card_sum,Fintype.card_prod,ord]
    linarith only [Nat.mul_le_mul_left u (bankSize (by omega : 1 ≤ r) small),
      Nat.mul_le_mul_right (2^((r-1)*a)) pay]
  refine ⟨J,G × (Fin r → K),inferInstance,inferInstance,inferInstance,inferInstance,
    w,ok,?_,repairLength (by omega : 1 ≤ r) up tp amt le (ord.le.trans cap),?_⟩
  · have ip : 0 < N := lt_of_lt_of_le (by positivity) big
    unfold J
    rw [Fintype.card_sum,Fintype.card_prod]
    change 0 < N*Fintype.card K+_
    positivity
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  exact repairCost up amt price

end
end Astra.Hamming.Sequential
