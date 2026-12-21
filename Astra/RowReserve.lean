/-
Adapted from Guillaume Baud (@Norm90732), Green40.green_40.f_eq_one_for_all.lean,
RFTail and complete. Apache-2.0. See LICENSE-Baud and NOTICE.md.
-/
module

public import Astra.RowShell
public import Astra.Lift

/-!
# Repairing a shell for simultaneous exact-distance colors

Use a field of order 2^((r−1)a). The extra r coordinates can be regrouped
as r−1 blocks of ra bits. For a missed head one new column supplies that
head, and r−1 new columns supply these blocks. The actual field degree
is logarithmic in the number of unlifted columns.
-/
@[expose] public section

namespace Astra.Hamming.Sequential
open Finset Green40Leaders Green40Record Real
open scoped Classical
noncomputable section

variable {m d q r e u P a : ℕ} {Y : Type} [AddCommGroup Y] {c : Fin m → Y}
  {S : Finset (Fin m)} {i : Fin m} {y : Y} {F : Finset (Finset (Fin m))}

variable {I G K : Type} [AddCommGroup G] [Field K] [Fintype K] {E : Finset G}

theorem bitEquiv (X Z : Type) [AddCommGroup X] [Module (ZMod 2) X] [Fintype X]
    [AddCommGroup Z] [Module (ZMod 2) Z] [Fintype Z]
    (sz : Fintype.card X=Fintype.card Z) : Nonempty (X ≃ₗ[ZMod 2] Z) := by
  rw [Module.card_eq_pow_finrank (K:=ZMod 2) (V:=X),
    Module.card_eq_pow_finrank (K:=ZMod 2) (V:=Z),ZMod.card] at sz
  exact ⟨LinearEquiv.ofFinrankEq _ _ (Nat.pow_right_injective (by decide : 2 ≤ 2) sz)⟩

abbrev Bank (E : Finset G) (r a : ℕ) := (↥E ⊕ Fin (r-1) × Word (r*a))

omit [AddCommGroup G] in
theorem bankSize (rp : 1 ≤ r) (room : E.card ≤ (2^a)^r) :
    Fintype.card (Bank E r a) ≤ r*2^a*2^((r-1)*a) := by
  simp only [Bank,Fintype.card_sum,Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,ZMod.card]
  rw [←pow_mul,mul_comm a r] at room
  have eq : a+(r-1)*a=r*a := by
    rw [add_comm,←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel rp]
  rw [mul_assoc,←pow_add,eq]
  linarith only [room,congrArg (fun x => x*2^(r*a)) (Nat.sub_add_cancel rp)]

theorem bank_hit [Module (ZMod 2) K] (rp : 1 ≤ r) (E : Finset G)
    (ord : Fintype.card K=2^((r-1)*a)) :
    ∃ b : Bank E r a → G × (Fin r → K), ∀ g ∈ E, ∀ z, ∃ A : Finset (Bank E r a),
      A.card=r ∧ ∑ i ∈ A, b i = (g,z) := by
  let T := Fin r → K
  let W := Fin (r-1) → Word (r*a)
  obtain ⟨e⟩ := bitEquiv W T (by
    simp only [W,T,Fintype.card_fun,Fintype.card_fin,ZMod.card,ord,←pow_mul];ring)
  let f := fun y : ↥E => (y.val,(0:T))
  let h := fun i : Fin (r-1) × Word (r*a) => ((0:G),e (reserve (r-1) (r*a) i))
  refine ⟨Sum.elim f h,?_⟩
  intro g hg z
  obtain ⟨w,rfl⟩ := e.surjective z
  obtain ⟨A,sz,val⟩ := reserveHit w
  let j : Bank E r a := Sum.inl ⟨g,hg⟩
  let k := Function.Embedding.inr (α:=↥E) (β:=Fin (r-1) × Word (r*a))
  have miss : j ∉ A.map k := by simp [k,j,mem_map]
  refine ⟨insert j (A.map k),by rw [card_insert_of_notMem miss,card_map,sz,Nat.sub_add_cancel rp],?_⟩
  rw [sum_insert miss,sum_map]
  change (g,(0:T))+(∑ i ∈ A, h i)=(g,e w)
  apply Prod.ext
  · simp [Prod.fst_sum,h]
  · simp only [Prod.snd_add,Prod.snd_sum,h,zero_add,←map_sum,val]

theorem repaired [Module (ZMod 2) K] {c : I → G} (rp : 1 ≤ r)
    (gen : Generates r c {0} E) (β : I ↪ K)
    (ord : Fintype.card K=2^((r-1)*a)) :
    ∃ w : (I × K) ⊕ Bank E r a → G × (Fin r → K), Generates r w {0} ∅ := by
  obtain ⟨b,hit⟩ := bank_hit rp E ord
  let f := lifted r c β
  refine ⟨Sum.elim f b,?_⟩
  rintro ⟨g,z⟩ _
  refine ⟨0,mem_singleton_self _,?_⟩
  by_cases bad : g ∈ E
  · obtain ⟨A,sz,val⟩ := hit g bad z
    refine ⟨A.map Function.Embedding.inr,by rw [card_map,sz],?_⟩
    rw [zero_add,sum_map]
    exact val
  · obtain ⟨p,hp,A,sz,val⟩ := gen.lift β (g,z) (fun h => bad (mem_product.mp h).1)
    have eq : p=0 := Prod.ext (mem_singleton.mp (mem_product.mp hp).1)
      (mem_singleton.mp (mem_product.mp hp).2)
    rw [eq,zero_add] at val
    refine ⟨A.map Function.Embedding.inl,by rw [card_map,sz],?_⟩
    rw [zero_add,sum_map]
    exact val

theorem room (rp : 3 ≤ r) (up : 1 ≤ u) (big : (2*u*r)^2 ≤ m)
    (miss : tolerance r u*e ≤ 2*m^r) :
    ∃ a : ℕ, 0 < (r-1)*a ∧ m ≤ 2^((r-1)*a) ∧ e ≤ (2^a)^r ∧
      u*(r*2^a) ≤ m ∧ 2^((r-1)*a) ≤ m^(r-1) := by
  have p : 0 < u*r := by positivity
  have mp : 0 < m := lt_of_lt_of_le (by positivity) big
  have enough : u*r ≤ m := (show u*r ≤ 2*u*r by linarith).trans
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans big)
  let a := Nat.log 2 (m/(u*r))
  obtain ⟨le,lt⟩ := dyadic _ (Nat.div_pos enough p)
  have pay : 2^a*(u*r) ≤ m := (Nat.le_div_iff_mul_le p).mp le
  have lower : m < 2*2^a*(u*r) := (Nat.div_lt_iff_lt_mul p).mp lt
  have unit : 2^a ≤ m := (Nat.le_mul_of_pos_right _ p).trans pay
  have small : m ≤ (2^a)^2 := by
    apply Nat.le_of_mul_le_mul_left _ mp
    linarith only [Nat.pow_le_pow_left lower.le 2,Nat.mul_le_mul_right ((2^a)^2) big]
  have ord : m ≤ 2^((r-1)*a) := by
    rw [mul_comm,pow_mul]
    exact small.trans (Nat.pow_le_pow_right (by positivity) (by omega))
  refine ⟨a,?_,ord,?_,by linarith only [pay],?_⟩
  · have g : 6 ≤ 2*u*r := by nlinarith
    have : 6^2 ≤ m := (Nat.pow_le_pow_left g 2).trans big
    by_contra! h
    rw [show (r-1)*a=0 by omega,pow_zero] at ord
    omega
  · apply Nat.le_of_mul_le_mul_left _ (tol_pos (show 1 ≤ r by omega) up)
    apply miss.trans
    have low : 2*m ≤ 8*u*r*2^a := by linarith only [lower,Nat.zero_le m]
    exact (Nat.mul_le_mul_right (m^r) (Nat.le_self_pow (by omega : r≠0) 2)).trans
      (by rw [←mul_pow,tolerance,←mul_pow];exact Nat.pow_le_pow_left low _)
  · rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left unit _

end
end Astra.Hamming.Sequential
