import V88.SixChain

/-!
Arbitrary hidden labels after the first two pairs. All later coefficients
may be combined, and all their cancellations survive. The only relevant
assumption is that their dependence on the first input is through x.
-/

open Finset
open Fintype (card)
open scoped Classical

noncomputable section

namespace V88.Join

variable {K Z I R S U X T : Type} [Field K] [AddCommGroup Z] [Module K Z]
    [AddCommGroup U] [Module K U]

structure Tail (K U Z X S I R T : Type) [Field K] [AddCommGroup U] [Module K U] where
  A : U →ₗ[K] (X × I → K)
  c : X × I → S × I → S × I → K
  q : X → S → I → S → K
  weight : X → S × I → T → R → K
  final : S × I → T → Z

variable [Fintype I] [Fintype S] [Fintype X] [Fintype T]

def Tail.contract (W : Tail K U Z X S I R T) : Interface K U Z X S I R where
  A := W.A
  c := W.c
  q := W.q
  p x v i r := ∑ t, W.weight x (v,i) t r • W.final (v,i) t

/-- All three sums are performed before the desired output is required. -/
def Tail.Output (W : Tail K U Z X S I R T) (row : S → I → R) (C : S × I → U →ₗ[K] Z) :
    Prop :=
  ∀ (u : U) (e : S × I) (s : S) (r : R),
    (∑ a : X × I, ∑ b : S × I, ∑ t : T,
      (W.A u a * W.c a b e * W.q a.1 b.1 a.2 s * W.weight a.1 b t r) • W.final b t) =
       if s = e.1 ∧ r = row e.1 e.2 then C e u else 0

theorem Tail.exact {W : Tail K U Z X S I R T} {row : S → I → R} {C : S × I → U →ₗ[K] Z}
    (h : W.Output row C) : Exact row C W.contract := by
  intro u e
  funext s r
  by_cases hs : s = e.1
  · simpa [sum_apply, contract, raw, smul_sum, mul_smul, Pi.single_apply, hs] using h u e s r
  · simpa [sum_apply, contract, raw, smul_sum, mul_smul, Pi.single_apply, hs] using h u e s r

/-- Full terminal recovery on all parallel copies is impossible even with
an arbitrary summation over the hidden labels in the suffix. -/
theorem six_tail {D : Type} [Fintype D] [Nonempty D] [FiniteDimensional K U]
    (C : (D → Fin 3) × (D → Bool) → U →ₗ[K] Z)
    (W : Tail K U Z (D → Fin 3) (D → Fin 3) (D → Bool) (D → Fin 3) T)
    (size : Module.finrank K U = 6 ^ card D)
    (good : ∀ e, Function.Injective (C e)) : ¬ W.Output rows C :=
  fun h => six_impossible C W.contract size good (Tail.exact h)

end V88.Join
