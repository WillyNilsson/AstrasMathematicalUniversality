module

public import Astra.CoreNeighbors

/-!
# Counting missing tail pairs

The deficit of a center is the number of ordered pairs of tail
coordinates that lead out of the selected class. Twice the number of
misses incident to one coordinate, or to two joined coordinates, is
bounded by the full deficit.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {I : Finset (Fin n)} {C H : Finset (Word n)}
  {x y z : Word n} {i j : Fin n}

def gapAt (H : Finset (Word n)) (y : Word n) (i j : Fin n) :=
  bit Hᶜ (toggle (toggle y i) j)

def gapRow (I : Finset (Fin n)) (H : Finset (Word n)) (y : Word n) (i : Fin n) :=
  ∑ j ∈ Iᶜ, gapAt H y i j

def gaps (I : Finset (Fin n)) (H : Finset (Word n)) (y : Word n) :=
  ∑ i ∈ Iᶜ, gapRow I H y i

theorem gapSymm (H : Finset (Word n)) (y : Word n) (i j : Fin n) :
    gapAt H y i j=gapAt H y j i := by rw [gapAt,gapAt,togglesCommute]

theorem gapRowSize (h : CoreClass I H) (y : Word n) (i : Fin n) :
    gapRow I H y i + stepsOn univ (bit H) (toggle y i) = Iᶜ.card+1 := by
  rw [stepsOn_split I,h,add_comm 1,←add_assoc,stepsOn_eq,gapRow,←sum_add_distrib]
  have e (k) : gapAt H y i k + bit H (toggle (toggle y i) k) = 1 := by
    by_cases mem : toggle (toggle y i) k ∈ H <;> simp [gapAt,bit,mem]
  simp [e]

theorem gapCount (h : CoreClass I H) (mem : y ∈ H) :
    gaps I H y + 2*(supported H y).card=Iᶜ.card*(Iᶜ.card+1) := by
  have v := sum_congr (s₁:=Iᶜ) rfl (fun i _ => gapRowSize h y i)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at v
  have a : stepsOn I (stepsOn univ (bit H)) y=n := by
    rw [stepsOn_comm,stepsOn_eq]
    have eq (x) := h x
    simp [eq]
  have b := twoOn y H
  rw [stepsOn_split I,a,stepsOn_eq] at b
  rw [show bit H y=1 by simp [bit,mem],mul_one] at b
  unfold gaps supported
  rw [←Nat.add_left_cancel b]
  exact v

theorem gapSubset (A : Finset (Fin n)) (sub : A ⊆ Iᶜ)
    (clean : ∀ i ∈ A, ∀ j ∈ A, gapAt H y i j=0) :
    2*(∑ i ∈ A, gapRow I H y i) ≤ gaps I H y := by
  let R := Iᶜ \ A
  have swap : (∑ i ∈ A, gapRow I H y i) = ∑ j ∈ R,∑ i ∈ A, gapAt H y j i := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    have e : (∑ j ∈ A, gapAt H y i j) = 0 := sum_eq_zero (fun j hj => clean i hi j hj)
    unfold gapRow
    rw [←sum_sdiff sub, e,add_zero]
    exact sum_congr rfl fun j _ => gapSymm _ _ _ _
  have bound : (∑ i ∈ A, gapRow I H y i) ≤ ∑ j ∈ R, gapRow I H y j := by
    rw [swap]
    apply sum_le_sum
    intro j _
    exact sum_le_sum_of_subset sub
  unfold gaps
  rw [←sum_sdiff sub]
  unfold R at bound
  omega

theorem gapSingle (mem : y ∈ H) (hi : i ∈ Iᶜ) :
    2*gapRow I H y i ≤ gaps I H y := by
  have e := gapSubset (H:=H) (y:=y) {i} (singleton_subset_iff.mpr hi) (by
    simp [gapAt,bit,toggleTwice,mem])
  simpa using e

theorem gapPair (mem : y ∈ H) (hi : i ∈ Iᶜ) (hj : j ∈ Iᶜ) (ne : i≠j)
    (more : toggle (toggle y i) j ∈ H) :
    2*(gapRow I H y i+gapRow I H y j) ≤ gaps I H y := by
  have sub : ({i,j} : Finset (Fin n)) ⊆ Iᶜ :=
    insert_subset hi (singleton_subset_iff.mpr hj)
  have eq : toggle (toggle y j) i ∈ H := by rw [togglesCommute];exact more
  have e := gapSubset (H:=H) (y:=y) _ sub (by simp [gapAt,bit,toggleTwice,mem,more,eq])
  rwa [sum_pair ne] at e

end
end Astra.Hamming
