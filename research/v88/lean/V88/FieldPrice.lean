import V88.Kernel
import V88.Untag

/-!
The OpenAI Price structure at the AAC rate for every finite subset of
a nonempty site type. All coefficients can be in the fraction field.
-/

open Tensor TensorClass Partitions
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

noncomputable section

namespace V88.Format

open scoped nonZeroDivisors

variable {X Y S A K : Type} [ValuedSeminormedRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] (F : Functional A S)
    (α : AbsoluteValue K ℝ) (ha : ∀ a : A, α (algebraMap A K a) = (abv A a : ℝ))

variable {I : Type} [Fintype I] [Finite X]

theorem quote_direct {s : Finset S} {L : Layout S X} (T : I → X → K)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (blocks : IsBlock s L T) :
    logBot (quote F α ha L (∑ i, T i)) =
      soft (rate F s) (fun i => logBot (quote F α ha L (T i))) := by
  let := Fintype.ofFinite X
  obtain ⟨d,U,hd,eq⟩ := clear A (fun z : I × X => T z.1 z.2)
  let Z (i : I) (x : X) := U (i,x)
  have carry (i : I) (x : X) : algebraMap A K (Z i x) = algebraMap A K d * T i x := eq (i,x)
  have nz (i : I) (x : X) (h : Z i x ≠ 0) : T i x ≠ 0 := by
    intro ht
    apply h
    apply IsFractionRing.injective A K
    rw [carry, ht, mul_zero, map_zero]
  have hb : IsBlock s L Z :=
    fun v hv i j x y r hx hy => blocks v hv i j x y r (nz i x hx) (nz j y hy)
  have sum (x : X) : algebraMap A K ((∑ i, Z i) x) = algebraMap A K d * (∑ i, T i) x := by
    simp [carry, Finset.mul_sum]
  let m := logBot (α (algebraMap A K d))
  have shift (Y : X → K) (B : X → A)
      (e : ∀ x, algebraMap A K (B x) = algebraMap A K d * Y x) :
      logBot (size F L B) = logBot (quote F α ha L Y) + m := by
    rw [← quote_spec F α ha L Y d B e, logBot_mul, add_comm]
  have h := disjoint F Z hs hL hb
  rw [shift _ _ sum] at h
  simp_rw [fun i => shift (T i) (Z i) (carry i), soft_add_const] at h
  have he := congrArg expBot h
  rw [expBot_add, expBot_add] at he
  have hp : expBot m ≠ 0 := by
    unfold m
    rw [expBot_logBot (α.nonneg _)]
    exact (α.pos hd).ne'
  exact expBot_injective (mul_right_cancel₀ hp he)

variable [Nonempty S]

def price (ultra : IsNonarchimedean α) : Price (rate F) α where
  toFlexPrice := flex F α ha ultra
  width_nonneg := rate_nonneg F
  width_singleton := rate_one F
  direct hs hL hT := quote_direct F α ha _ hs hL hT

theorem on_ring (ultra : IsNonarchimedean α) (L : Layout S X) (T : X → A) :
    (price F α ha ultra).val L (algebraMap A K ∘ T) = logBot (size F L T) :=
  flex_on_ring F α ha ultra L T

end V88.Format
