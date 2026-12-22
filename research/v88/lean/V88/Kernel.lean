import V88.Known
import V88.Operations

/-!
A pure field kernel factors sitewise. Clear all denominators, including the
common scalar, but charge only for the size of the full entry at each sample.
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

variable [Nonempty S]

theorem pure_scale [Finite X] (L : Layout S X) (T f : X → K)
    (hf : L.Pure f) (small : ∀ x, α (f x) ≤ 1) :
    quote F α ha L (fun x => f x * T x) ≤ quote F α ha L T := by
  classical
  let := Fintype.ofFinite X
  obtain ⟨s,z,g,hg,eq⟩ := hf
  obtain ⟨e,a,he,ea⟩ := clear A (fun _ : Unit => z)
  obtain ⟨d,b,hd,db⟩ := clear A (fun t : s × X => g t.1 t.2)
  obtain ⟨m,U,hm,mU⟩ := clear A T
  let D := e*d^s.card
  have good : algebraMap A K D ≠ 0 := by
    simp [D,he,hd]
  let w (i : s) (x : X) := b (i,x)
  have read (i : s) : L.At i (w i) := by
    intro x y same
    apply IsFractionRing.injective A K
    rw [show w i x = b (i,x) from rfl, show w i y = b (i,y) from rfl,
        db, db, hg _ _ _ same]
  have hw (x : X) : algebraMap A K (a () * ∏ i : s, w i x) =
      algebraMap A K D * f x := by
    rw [map_mul, ea, map_prod, eq]
    simp only [w, db, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, D, map_mul, map_pow]
    rw [← Finset.prod_coe_sort s (fun i => g i x)]
    ring
  have bd (x : X) : abv A (a () * ∏ i : s, w i x) ≤ abv A D := by
    rw [← NNReal.coe_le_coe, ← ha, ← ha, hw, map_mul]
    exact mul_le_of_le_one_right (α.nonneg _) (small x)
  let W (x : X) := (a () * ∏ i : s, w i x) * U x
  have hW (x : X) : algebraMap A K (W x) =
      algebraMap A K (D*m) * (f x * T x) := by
    unfold W
    rw [map_mul, hw, mU, map_mul _ D m, mul_mul_mul_comm]
  apply le_of_mul_le_mul_left _ (α.pos (show algebraMap A K (D*m) ≠ 0 by
    rw [map_mul]
    exact mul_ne_zero good hm))
  rw [quote_spec F α ha L _ _ _ hW, map_mul, map_mul, mul_assoc,
    quote_spec F α ha L T _ _ mU, ha]
  exact scaled F L U Subtype.val w (a ()) D read bd

theorem kernel [Fintype X] [Finite Y] {L : Layout S X} {M : Layout S Y}
    {T : X → K} {U : Y → K} {f : X × Y → K} (hf : (L.prod M).Pure f)
    (hi : ∀ i, α (f i) ≤ 1) (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    quote F α ha M U ≤ quote F α ha L T := by
  have le := quote_contract F α ha L M
    (fun p => f p * tmul T (1 : Y → K) p) U (by simpa [mul_comm] using h)
  refine le.trans ((pure_scale F α ha _ _ _ hf hi).trans ?_)
  rw [quote_tmul]
  exact mul_le_of_le_one_right (quote_nonneg ..) (quote_ones ..)

/-- An actual ERH flexible price on all finite layouts over the field. -/
def flex (ultra : IsNonarchimedean α) : FlexPrice S α where
  val L T := logBot (quote F α ha L T)
  ultra := ultra
  val_eq_bot := by intros; rw [logBot_eq_bot, quote_zero]
  val_tmul := by intros; rw [quote_tmul, logBot_mul]
  val_smul := by intros; rw [quote_smul, logBot_mul]
  mono_kernel hf hi h := logBot_mono (quote_nonneg ..) (kernel F α ha hf hi h)

theorem flex_on_ring [Finite X] (ultra : IsNonarchimedean α) (L : Layout S X) (U : X → A) :
    (flex F α ha ultra).val L (algebraMap A K ∘ U) = logBot (size F L U) := by
  exact congrArg logBot (of_ring F α ha L U)

end V88.Format
