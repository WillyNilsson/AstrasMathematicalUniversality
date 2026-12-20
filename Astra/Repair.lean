module

public import Astra.Transfer
public import Astra.Primary

/-!
# Repairing every exception in one product group

The reserve has r independent blocks of 2^d positions, one per d-bit label,
including zero. Thus every reserve syndrome costs *exactly* r positions.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {I G : Type} [AddCommGroup G] {n r d : ℕ}

def reserve (r d : ℕ) (p : Fin r × Word d) : Fin r → Word d :=
  fun i => if i = p.1 then p.2 else 0

theorem reserveHit (z : Fin r → Word d) :
    ∃ B : Finset (Fin r × Word d), B.card = r ∧ ∑ p ∈ B, reserve r d p = z := by
  let f : Fin r ↪ Fin r × Word d := ⟨fun i => (i,z i),fun _ _ h => congrArg Prod.fst h⟩
  refine ⟨univ.map f,by simp,?_⟩
  rw [sum_map]
  funext a
  rw [Finset.sum_apply]
  change (∑ i : Fin r, if a = i then z i else 0) = z a
  simp

def joined (c : I → G) (r d : ℕ) : I ⊕ (Fin r × Word d) → G × (Fin r → Word d) :=
  Sum.elim (fun i => (c i,0)) (fun p => (0,reserve r d p))


def repaired (T E : Finset G) (r d : ℕ) : Finset (G × (Fin r → Word d)) :=
  (T ×ˢ univ) ∪ (E ×ˢ {0})

theorem repair {c : I → G} {T E : Finset G} (gen : Generates r c T E) (d : ℕ) :
    Generates r (joined c r d) (repaired T E r d) ∅ := by
  rintro ⟨g,z⟩ _
  by_cases bad : g ∈ E
  · obtain ⟨B,hB,hz⟩ := reserveHit z
    let f : Fin r × Word d ↪ I ⊕ (Fin r × Word d) := Function.Embedding.inr
    refine ⟨(g,0),mem_union_right _ (mem_product.mpr ⟨bad,mem_singleton_self _⟩),
      B.map f,by rw [card_map,hB],?_⟩
    rw [sum_map]
    apply Prod.ext
    · simp [Prod.fst_sum,joined,f]
    · simp [Prod.snd_sum,joined,f,hz]
  · obtain ⟨t,ht,A,sz,eq⟩ := gen g bad
    let f : I ↪ I ⊕ (Fin r × Word d) := Function.Embedding.inl
    refine ⟨(t,z),mem_union_left _ (mem_product.mpr ⟨ht,mem_univ _⟩),
      A.map f, by rw [card_map,sz],?_⟩
    rw [sum_map]
    apply Prod.ext
    · simpa [Prod.fst_sum,joined,f] using eq
    · simp [Prod.snd_sum,joined,f]

omit [AddCommGroup G] in
theorem repairSize (T E : Finset G) :
    (repaired T E r d).card ≤ T.card*(2^d)^r + E.card := by
  unfold repaired
  apply (card_union_le _ _).trans
  rw [card_product,card_product,card_singleton,mul_one,card_univ,
    Fintype.card_fun, Fintype.card_fin,wordCard]

theorem repairedCover [Fintype G] [Fintype I] [Module (ZMod 2) G] {c : I → G} {T E : Finset G}
    (gen : Generates r c T E) (fit : Fintype.card I + r*2^d ≤ n) :
    ∃ C : Finset (Word n), Exact r C ∧
      C.card*(Fintype.card G*(2^d)^r) ≤ 2^n*(T.card*(2^d)^r+E.card) := by
  obtain ⟨C,cov,price⟩ := transfer (n:=n) (repair gen d) (by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,wordCard]
    exact fit)
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,wordCard] at price
  exact ⟨C,cov,price.trans (Nat.mul_le_mul_left _ (repairSize T E))⟩

end
end Astra.Hamming
