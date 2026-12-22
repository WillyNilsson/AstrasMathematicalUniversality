import V88.PrimeTests

/-! Express the sharp ground-ring test entirely by upper bounds for
ordinary AAC functionals dominated on constant tensors. Crucially this
test imposes no equalities for wires. -/

open NumberField IsDedekindDomain Real Tensor TensorClass Finset
open scoped NNReal Classical Pointwise

noncomputable section

namespace V88.Places

variable {K : Type} [Field K] [NumberField K]
    (F : GeodesicFunctional (𝓞 K)) (a : TensorClass (𝓞 K) Plane)

def upper (v : ValuedPoint (𝓞 K)) (u : ℝ) : Prop :=
  ∀ G : Functional v.Ω Plane, F.logBounds.map v.boundBaseChange ≤ G.logBounds →
    G (TensorClass.map (algebraMap (𝓞 K) v.Ω) a) ≤ exp u

theorem upper_of_implied {v : ValuedPoint (𝓞 K)} {u : ℝ} (hu : implied F a v u) :
    upper F a v u := by
  intro G hG
  let D := F.logBounds.map v.boundBaseChange
  let p := v.boundBaseChange (a,u)
  have rel : p ≼ (D : Set _) := hu
  exact G.isAsympMonotone.le_exp (p := p) (B := D) rel (fun q hq => hG hq)

theorem implied_of_upper {v : ValuedPoint (𝓞 K)} {u b : ℝ}
    (hu : upper F a v u) (hb : u < b) : implied F a v b := by
  let p := v.boundBaseChange (a,b)
  have rel : p ≼ F.logBounds.map v.boundBaseChange := by
    apply Tensor.rel_of_forall_lt (F.exists_rel_map_boundBaseChange v)
    intro G hG
    exact (hu G hG).trans_lt (exp_lt_exp.mpr hb)
  exact rel

def UnpinnedTests : Prop :=
  ∀ (T : TensorClass (𝓞 K) Plane) (h : ℝ), 0 < F T → T.mass ≤ exp h →
  ∀ (S : Finset (Prime K)) (v : S → ValuedPoint (𝓞 K)) (t u : S → ℝ),
    (∀ p, 0 < t p) → (∀ p, AtRate (v p) p (t p)) →
    (∀ p, upper F T (v p) (u p)) →
    ∑ p : S, p.val.normalizedLogNorm * ((log (F T) - u p) / t p) ≤ h

theorem iff_unpinned : F.ObeysLiouville ↔ UnpinnedTests F := by
  rw [iff_primes]
  constructor
  · intro test T h pos small S v t u ht hv hu
    let B := ∑ p : S, p.val.normalizedLogNorm
    let A := ∑ p : S, p.val.normalizedLogNorm * ((log (F T) - u p) / t p)
    have hB : 0 ≤ B := sum_nonneg fun p _ => p.val.normalizedLogNorm_pos.le
    change A ≤ h
    by_contra! fail
    let e := (A-h)/(1+B)
    have ep : 0 < e := div_pos (sub_pos.mpr fail) (by positivity)
    have eq : e * (1+B) = A-h := div_mul_cancel₀ _ (by positivity)
    have res := test T h pos small S v t (fun p => u p + e*t p) ht hv (fun p =>
      implied_of_upper F T (hu p) (lt_add_of_pos_right _ (mul_pos ep (ht p))))
    have same : A - B*e ≤ h := by
      refine le_trans (le_of_eq ?_) res
      dsimp [A, B]
      rw [sum_mul, ← sum_sub_distrib]
      apply sum_congr rfl
      intro p _
      have := ht p
      field_simp
      ring
    linarith
  · intro test T h pos small S v t u ht hv hu
    exact test T h pos small S v t u ht hv (fun p => upper_of_implied F T (hu p))

end V88.Places
