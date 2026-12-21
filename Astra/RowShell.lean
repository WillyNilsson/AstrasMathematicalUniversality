module

public import Astra.RowGrowth

/-!
# An almost-spanning exact binary shell with controlled length

No target labels occur in this version. We can therefore repair the
shell once in a linear alphabet and obtain every color simultaneously.
-/
@[expose] public section

namespace Astra.Hamming.Sequential
open Finset Green40Leaders Green40Record Real
open scoped Classical
noncomputable section

variable {m d q r e u P a : ℕ} {Y : Type} [AddCommGroup Y] {c : Fin m → Y}
  {S : Finset (Fin m)} {i : Fin m} {y : Y} {F : Finset (Finset (Fin m))}

open Green40Record.RFSpread

variable {t : ℕ}

def Almost (r u t : ℕ) : Prop :=
  ∃ (I G : Type) (_ : Fintype I) (_ : AddCommGroup G) (_ : Fintype G)
    (_ : Module (ZMod 2) G) (c : I → G) (E : Finset G),
      Generates r c {0} E ∧
      (2*u*r)^2 ≤ Fintype.card I ∧
      Fintype.card I ≤ 2^(shellCoeff r*t*u^(r^2)) ∧
      Fintype.card G ≤ (Fintype.card I)^r ∧
      (u*Fintype.card I)^r ≤ (u+2)^r*(r.factorial*Fintype.card G) ∧
      tolerance r u*E.card ≤ 2*Fintype.card G

theorem shellField (K Y : Type) [Field K] [Fintype K] [Module (ZMod 2) K]
    [AddCommGroup Y] [Fintype Y] [Module (ZMod 2) Y]
    (rp : 3 ≤ r) (up : 1 ≤ u) (tp : 1 ≤ t) (log : u ≤ 2^t)
    (ord : Fintype.card K = order r u)
    (lo : baseCount r u (order r u) ≤ m)
    (hi : m ≤ 6*r.factorial*baseCount r u (order r u))
    (top : order r u*Fintype.card Y ≤ 2*(baseCount r u (order r u))^r)
    (low : (u+1)*(Fintype.card K*Fintype.card Y) ≤ u*m.choose r)
    (cost : (u*m)^r ≤ (u+2)^r*(r.factorial*(Fintype.card K*Fintype.card Y)))
    (room : m.choose r ≤ 3^r*(Fintype.card K*Fintype.card Y)) : Almost r u t := by
  obtain ⟨uq,rq,large,high⟩ :=
    order_enough rp up ((order_range r up).1.trans_eq ord.symm)
  obtain ⟨_,mr,_,len,long⟩ := base_limits (r:=r) up uq
  rw [ord] at long len mr
  obtain ⟨c,B,F,few,pack⟩ := matched Y (by omega : 2 ≤ r) up (tol_pos (by omega : 1 ≤ r) up)
    (mr.trans lo) low room (by rw [ord];exact long.trans lo) high
  obtain ⟨w,miss⟩ := place 0 K (by omega : 1 ≤ r) rq large few (u:=c) (P:=F) pack
  let W := Fin (2*Fintype.card Y+0) → K
  let G := Y × Ambient 0 K Y r
  let N := Fintype.card K^(2*Fintype.card Y)
  have gs : Fintype.card G = Fintype.card K*Fintype.card Y*N^r := by
    unfold G N
    rw [Fintype.card_prod,card_ambient 0 K Y (by omega : 1 ≤ r),←pow_mul,
      mul_comm (2*Fintype.card Y) r,pow_succ]
    ring
  have count : Fintype.card (Fin m × W) = m*N := by
    simp only [W,N,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,add_zero]
  refine ⟨Fin m × W,G,inferInstance,inferInstance,inferInstance,inferInstance,
    w,_,?_,?_,?_,?_,?_,miss⟩
  · intro g hg
    have mem := not_not.mp (mt mem_compl.mpr hg)
    obtain ⟨A,ha,v,eq⟩ := mem_expanded.mp mem
    let f : Fin m ↪ Fin m × W := ⟨fun i => (i,v i),fun _ _ h => congrArg Prod.fst h⟩
    refine ⟨0,mem_singleton_self _,A.map f,by rw [card_map];exact (mem_powersetCard.mp ha).2,?_⟩
    rw [zero_add,sum_map]
    exact eq
  · rw [count]
    exact (len.trans lo).trans (Nat.le_mul_of_pos_right _ (by unfold N;positivity))
  · rw [count]
    unfold N
    rw [ord]
    exact sizes rp up tp log hi top
  · have a : Fintype.card K*Fintype.card Y ≤ m.choose r := by
      apply Nat.le_of_mul_le_mul_left _ up
      exact (Nat.mul_le_mul_right _ (Nat.le_succ u)).trans low
    rw [gs,count,mul_pow]
    exact Nat.mul_le_mul_right _ (a.trans (Nat.choose_le_pow _ _))
  · rw [gs,count,←mul_assoc u,mul_pow]
    exact (Nat.mul_le_mul_right (N^r) cost).trans_eq (by ring)

theorem almost (rp : 3 ≤ r) (up : 1 ≤ u) (tp : 1 ≤ t) (log : u ≤ 2^t) :
    Almost r u t := by
  let K := GaloisField 2 (index r u)
  let _ : Fintype K := Fintype.ofFinite K
  have ord : Fintype.card K = order r u := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 _ (Nat.succ_ne_zero _)
  have uq := (order_enough rp up (order_range r up).1).1
  obtain ⟨en,_,big,_,_⟩ := base_limits (r:=r) up uq
  obtain ⟨b,low,top⟩ := dyadicHead (by omega : 1 ≤ r) (up.trans uq) en
  obtain ⟨m,lo,hi,x,y,z⟩ := roundRoot (by omega : 1 ≤ r) up big low top
  exact shellField (m:=m) K (Word b) rp up tp log ord lo hi (by rw [wordCard];exact top)
    (by rw [wordCard,ord];exact x) (by rw [wordCard,ord];exact y)
    (by rw [wordCard,ord];exact z)

end
end Astra.Hamming.Sequential
