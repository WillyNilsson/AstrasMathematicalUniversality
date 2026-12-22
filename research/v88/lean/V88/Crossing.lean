import V88.Network
import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Extraction
import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Energy

/-!
The integral shifted crossing of OpenAI, evaluated by an AAC Functional.
No rank preservation or change of characteristic is assumed.
-/

open Tensor TensorClass Partitions Real Finset Filter Topology
open OAI.NumberTheory.Transcendence.Shared.SpectralBooks Fermion
open Fintype (card)

noncomputable section

namespace V88.Crossing

open Network

variable {K V X Y R S : Type} [ValuedSeminormedRing K] [Fintype V] [Nonempty V]
    [Fintype X] [Fintype Y] [Fintype R] [Fintype S]
    [Nonempty X] [Nonempty Y] [Nonempty R] [Nonempty S]

def cost (F : Functional K V) (i j k l u v : V) (x y r : ℝ) :=
  (F.dist i u + F.dist j v)*x + (F.dist k u + F.dist l v)*y + F.dist u v*r

def lift (K : Type) [ValuedSeminormedRing K] (a : X → Y → R → ℤ) (i : X) (j : Y) (r : R) : K :=
  a i j r

theorem estimated (F : Functional K V) (i j k l u v : V)
    (L M : X → Y → R → ℤ) :
    F (classOf (endpoints i j k l) (evaluate (lift K L) (lift K M))) ≤
      exp (cost F i j k l u v (log (card X)) (log (card Y)) (log (card R))) := by
  have b := contract F id i j k l u v (lift K L) (lift K M)
    (fun _ _ _ => abv_intCast_le_one _) (fun _ _ _ => abv_intCast_le_one _)
  rw [Functional.comap_id] at b
  simp only [Functional.apply_add, Functional.apply_wire, ← exp_add] at b
  simpa only [cost, add_mul] using b

theorem finite (F : Functional K V) (i j k l p q r s : V)
    (A : Factors X Y R S) [DecidableEq X] [DecidableEq Y]
    (ha : ∀ i j a b, A.entry i j a b = if i = j ∧ a = b then 1 else 0) :
    F.dist i j * log (card X) + F.dist k l * log (card Y) ≤
      max (cost F i j k l p q (log (card X)) (log (card Y)) (log (card R)))
          (cost F i j l k r s (log (card X)) (log (card Y)) (log (card S))) +
        F.ghzRate id * log 2 := by
  let m := evaluate (lift K A.plusLeft) (lift K A.plusRight)
  let n := evaluate (lift K A.minusLeft) (lift K A.minusRight)
  let a := cost F i j k l p q (log (card X)) (log (card Y)) (log (card R))
  let b := cost F i j l k r s (log (card X)) (log (card Y)) (log (card S))
  let parts (d : Bool) : Quad X Y → K := if d then m else n ∘ reverseY
  have sum : (diag : Quad X Y → K) = ∑ d, parts d := by
    rw [Fintype.sum_bool]
    funext w
    have hh := congrArg (Int.cast : ℤ → K) (ha w.1.1 w.1.2 w.2.1 w.2.2)
    by_cases h : w.1.1 = w.1.2 ∧ w.2.1 = w.2.2 <;>
      simpa [parts, m, n, evaluate, lift, reverseY, Network.diag, Factors.entry, h] using hh.symm
  have each (d : Bool) (_ : d ∈ univ) :
      F.comap id (classOf (endpoints i j k l) (parts d)) ≤ exp (max a b) := by
    rw [Functional.comap_id]
    cases d
    · exact (F.isAsympMonotone.monotone (reverse_le i j k l n)).trans
        ((estimated F i j l k r s A.minusLeft A.minusRight).trans
          (exp_le_exp.2 (le_max_right a b)))
    · exact (estimated F i j k l p q A.plusLeft A.plusRight).trans
        (exp_le_exp.2 (le_max_left a b))
  have hs := F.apply_sum_le id univ (μ := parts) (exp_pos (max a b)).le each
  rw [Functional.comap_id, ← sum, card_univ, Fintype.card_bool, Nat.cast_ofNat, ← exp_add] at hs
  have bound := (F.isAsympMonotone.monotone (wires_le i j k l)).trans hs
  rw [Functional.apply_add, Functional.apply_wire, Functional.apply_wire, ← exp_add] at bound
  exact exp_le_exp.1 bound

end V88.Crossing
