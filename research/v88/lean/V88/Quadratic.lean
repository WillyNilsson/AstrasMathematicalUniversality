import V88.Polar

/-! Quadratic phases in additive notation. The values of the phase Q
may live in a larger group than the polar pairing (e.g. fourth roots
versus signs for qubits). The remainder is one character. -/

namespace V88.Hyperbolic

open Finset Matrix

variable {R J V W E : Type*} [CommRing R] [Fintype J]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [AddCommGroup E]

def copies (Q : V → E) (x : Copies J V) :=
  Q x.1 + (∑ i, Q (x.2.1 i)) + ∑ i, Q (x.2.2 i)

def pairs (Q : V → E) (f : W →+ E) (B : V →ₗ[R] V →ₗ[R] W) (x : Copies J V) :=
  Q x.1 + f (dot B x.2.1 x.2.2)

variable (Q : V → E) (f : W →+ E) (B : V →ₗ[R] V →ₗ[R] W)
    (q : ∀ a b, Q (a+b) = Q a + Q b + f (B a b))

include q in
theorem all_copies (x y : Copies J V) :
    copies Q (x+y) = copies Q x + copies Q y + f (original B x y) := by
  simp only [copies, original, dot, Prod.fst_add, Prod.snd_add, Pi.add_apply, q,
    map_add, map_sum, sum_add_distrib]
  abel

include q in
theorem all_pairs (symm : ∀ a b, B a b = B b a) (x y : Copies J V) :
    pairs Q f B (x+y) = pairs Q f B x + pairs Q f B y + f (paired B x y) := by
  simp only [pairs, paired, Prod.fst_add, Prod.snd_add, q, add_dot, dot_add, map_add]
  rw [flip B symm y.2.1 x.2.2]
  abel

include q in
theorem difference [LinearOrder J] (symm : ∀ a b, B a b = B b a)
    (A : Matrix J J R) (h : Aᵀ * A = -1) :
    ∃ χ : Copies J V →+ E, ∀ x, copies Q (convert A x) = pairs Q f B x + χ x := by
  let g (x : Copies J V) := copies Q (convert A x) - pairs Q f B x
  have ha (x y : Copies J V) : g (x+y) = g x + g y := by
    unfold g
    rw [convert_add, all_copies Q f B q, all_pairs Q f B q symm, polar B A h]
    abel
  have hz : g 0 = 0 := by simpa using ha 0 0
  let χ : Copies J V →+ E := { toFun := g, map_zero' := hz, map_add' := ha }
  refine ⟨χ,fun x => ?_⟩
  change _ = _ + g x
  unfold g
  abel

end V88.Hyperbolic
