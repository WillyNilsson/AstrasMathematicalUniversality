module

public import Astra.Nested

/-!
# Two short binary colorings for repairs

The first is a five-bit syndrome on eleven columns. The second uses
a seven-bit syndrome on 21 columns, with a choice of two distinct
directions for every syndrome, including zero. These two explicit
witnesses are much smaller than the binary cubes that they color.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Astra.SmallCover Astra.Preparata
open scoped Classical
noncomputable section

namespace SeedRepair

def small : Array ℕ := #[0,1,2,4,8,16,3,5,6,31,0]

def columns : Array ℕ := #[97,36,39,67,107,49,25,127,82,25,96,17,10,102,61,63,56,33,14,22,11]

def labels : Array ℕ := #[0,2,4,7,7,7,7,5,8,6,6,4,6,8,8,5,8,1,4,2,3]

def index (i : Fin 21) : Fin 9 := ⟨labels[i.val]?.getD 0 % 9,Nat.mod_lt _ (by decide)⟩

theorem smallCheck : ∀ z : Fin 32, ∃ i j : Fin 11, i ≠ j ∧
    ((small[i.val]?.getD 0) ^^^ (small[j.val]?.getD 0)) = z.val := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem largeCheck : ∀ z : Fin 128, ∃ i j : Fin 21, index i ≠ index j ∧
    ((columns[i.val]?.getD 0) ^^^ (columns[j.val]?.getD 0)) = z.val := by
  decide +kernel

theorem short : TwoColors 11 (Word 5) := by
  refine columnColors (binaryColumns 5 small) ?_
  intro x
  obtain ⟨z,rfl⟩ := onto 5 x
  obtain ⟨i,j,ne,e⟩ := smallCheck z
  exact ⟨i,j,ne,by simpa only [binaryColumns,unpack] using congrArg (bits 5) e⟩

theorem wide : TwoColors 168 (Word 13) := by
  let K := GaloisField 2 3
  let _ : Fintype K := Fintype.ofFinite K
  have ord : Fintype.card K = 8 := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 3 (by decide)
  let lab : Fin 9 ≃ Option K := Fintype.equivOfCardEq (by rw [Fintype.card_option,ord];rfl)
  let pos : (Fin 21 × K) ≃ Fin 168 := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,ord,Fintype.card_fin,Fintype.card_fin])
  let c := fun x : Fin 21 × K => (binaryColumns 7 columns x.1,direction (lab (index x.1)) x.2)
  apply TwoColors.map (A:=Word 7 × K × K) _
    (by rw [Fintype.card_prod,Fintype.card_prod,ord,wordCard,wordCard];decide)
  refine columnColors (fun i => c (pos.symm i)) ?_
  rintro ⟨x,g⟩
  obtain ⟨z,rfl⟩ := onto 7 x
  obtain ⟨i,j,ne,e⟩ := largeCheck z
  obtain ⟨u,v,h⟩ := directionSpan (lab.injective.ne ne) g
  have diff : (i,u) ≠ (j,v) := fun eq => ne (congrArg index (congrArg Prod.fst eq))
  refine ⟨pos (i,u),pos (j,v),pos.injective.ne diff,?_⟩
  simp only [Equiv.symm_apply_apply]
  have main : binaryColumns 7 columns i+binaryColumns 7 columns j = bits 7 z.val := by
    simpa only [binaryColumns,unpack] using congrArg (bits 7) e
  exact Prod.ext main h

end SeedRepair

theorem nested74 :
    ClassCover 64 74 ∧ TwoColors 74 (Word 11) :=
  TwoColors.nest (j:=2) (l:=10) SeedRepair.short (by decide)

theorem nested4169 :
    ClassCover 4096 4169 ∧ TwoColors 4169 (Word 23) :=
  TwoColors.nest (j:=5) (l:=73) nested74.2 (by decide)

theorem nested16551 :
    ClassCover 16384 16551 ∧ TwoColors 16551 (Word 27) :=
  TwoColors.nest (j:=6) (l:=167) SeedRepair.wide (by decide)

end
end Astra.Hamming
