module

public import Astra.TailCharge

/-!
# An improvement for every single-class repair

Whenever the centers satisfy the standard cost bound, twice the size
of the core is at most 2l² - l + 3. In particular a square core with
side at least four always needs more than that many repair bits.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {n m k l : ℕ} {I : Finset (Fin n)} {C H : Finset (Word n)}

theorem insideCredits (cov : Exact 2 C) (H : Finset (Word n)) :
    2*H.card ≤ ∑ y ∈ C, ((supported H y).card+(privateHits C H y).card) := by
  have one (x : Word n) :
      2*bit H x ≤ (C.filter (fun y => x ∈ supported H y)).card +
      (C.filter (fun y => x ∈ privateHits C H y)).card := by
    by_cases h : x ∈ H
    · simpa only [bit,ite_true,h,mul_one,supported,privateHits,mem_inter,true_and] using
        twoCredits cov x
    · simp [bit,h]
  have bound := sum_le_sum (s:=univ) (fun x _ => one x)
  rw [←mul_sum,sum_add_distrib,incidenceSum (supported H),
    incidenceSum (privateHits C H)] at bound
  rw [sum_add_distrib]
  simpa only [show ∑ x, bit H x = H.card by simp [bit]] using bound

theorem CoreClass.tightBudget (h : CoreClass I H) (sub : C ⊆ H) (cov : Exact 2 C) :
    4*H.card + (3*Iᶜ.card)*C.card ≤ (3+2*(Iᶜ.card*(Iᶜ.card+1)))*C.card := by
  have each (y) (mem : y ∈ C) :
      2*((supported H y).card+(privateHits C H y).card)+3*Iᶜ.card+gaps I H y ≤
        (3+2*(Iᶜ.card*(Iᶜ.card+1))) + debit I C H y := by
    have d := doubleAdd C H y
    have p := partnerCharge h sub cov mem
    have s := gapCount h (sub mem)
    omega
  have g := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul] at g
  linarith only [g,insideCredits cov H,debitSum h sub]

theorem ClassCover.strongLoss (h : ClassCover m n) :
    2*m+(n-m) ≤ 2*(n-m)^2+3 := by
  obtain ⟨I,H,C,sz,core,sub,cov,price⟩ := h
  have b := core.tightBudget sub cov
  have ord := core.order
  rw [sz] at ord
  rw [card_compl,Fintype.card_fin,sz] at b
  have mp : 0 < m := Nat.pos_of_ne_zero (fun e => by
    rw [e,zero_mul] at ord
    exact (by positivity : 0 < 2^n).ne ord)
  have pay : C.card*m ≤ 2*H.card := by
    rw [←ord] at price
    apply Nat.le_of_mul_le_mul_left _ mp
    linarith only [price]
  obtain ⟨x,hx,_⟩ := cov 0
  have cp := card_pos.mpr (show C.Nonempty from ⟨x,hx⟩)
  apply Nat.le_of_mul_le_mul_left _ cp
  linarith only [b,pay]

theorem tailFloor (ok : (tailsFor m).Nonempty) (fit : k^2 ≤ m) (large : 4 ≤ k) :
    k+1 ≤ minTail m := by
  have p := ((Nat.sInf_mem ok : ClassCover m (m+minTail m))).strongLoss
  rw [Nat.add_sub_cancel_left] at p
  change 2*m+minTail m ≤ 2*(minTail m)^2+3 at p
  have e := tailLower ok fit
  by_contra! h
  rw [show minTail m=k by omega] at p
  omega

theorem minTail16 : minTail 16 = 5 := by
  have hit : 5 ∈ tailsFor 16 := tailHit (recursiveColors 1).1 rfl
  exact le_antisymm (Nat.sInf_le hit) (tailFloor (k:=4) ⟨_,hit⟩ (by decide) le_rfl)

theorem tailFloor1024 : 33 ≤ minTail 1024 ∧ minTail 1024 ≤ 40 :=
  ⟨tailFloor (k:=32) ⟨40,tailHit smaller1064.1 rfl⟩ (by decide) (by decide),minTail1024.2⟩

theorem tailFloor65536 : 257 ≤ minTail 65536 ∧ minTail 65536 ≤ 275 :=
  ⟨tailFloor (k:=256) ⟨275,tailHit nested65811.1 rfl⟩ (by decide) (by decide),minTail65536.2⟩

theorem tailFloor1048576 : 1025 ≤ minTail 1048576 ∧ minTail 1048576 ≤ 1063 :=
  ⟨tailFloor (k:=1024) ⟨1063,tailHit nested1049639.1 rfl⟩ (by decide) (by decide),minTail1048576.2⟩

end
end Astra.Hamming
