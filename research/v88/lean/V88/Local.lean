import New.Seed.Tensor.Functional
import Lib.Analysis.TensorPowerTrick
import Lib.Entropy.MethodOfTypes
import Lib.Growth.Logarithm

/-!
A local multiplier of nonarchimedean absolute value at most one.
The type argument uses the tools of Gaussian.Layout.Comparison, but works
already for Tensor.Functional, prior to choosing any plane.
-/

open Finset Tensor TensorClass Partitions Real Discrete
open Fintype (card)

noncomputable section

namespace V88.Local

variable {K Ω V P : Type} [ValuedSeminormedRing K] [Fintype Ω] [Fintype V]
    [Nonempty V] (F : Functional K P) (y : V → P)
    {κ : Partitions V Ω} {μ : Ω → K}

/-- A weight multiplier read at a single slot can be absorbed there. -/
theorem multiply (v : V) (f : Ω → K) (small : ∀ s, abv K (f s) ≤ 1)
    (known : ∀ s t, κ v s t → f s = f t) :
    F.comap y (classOf κ (fun s => f s * μ s)) ≤ F.comap y (classOf κ μ) := by
  classical
  refine le_of_forall_pow_le_pow_mul_exp (c := 0)
    (d := F.ghzRate y * card Ω) ((F.comap y).nonneg _) fun n _ => ?_
  let τ (s : Fin n → Ω) := ∏ i, f (s i)
  have inv (σ : Equiv.Perm (Fin n)) (s : Fin n → Ω) : τ (σ • s) = τ s :=
    Equiv.prod_comp σ.symm (fun i => f (s i))
  let types := univ.image τ
  let k := Partitions.pi fun _ : Fin n => κ
  let m (s : Fin n → Ω) := ∏ i, μ (s i)
  have few : log #types ≤ card Ω * log (n + 1) := by
    simpa using log_natCast_le_log_natCast (card_image_le_of_smul inv)
  let piece (c : K) (s : Fin n → Ω) := if τ s = c then m s else 0
  have cap (c : K) (hc : c ∈ types) :
      F.comap y (classOf k (c • piece c)) ≤ F.comap y (classOf κ μ) ^ n := by
    have hc' : abv K c ≤ 1 := by
      obtain ⟨w, _, rfl⟩ := mem_image.1 hc
      unfold τ
      rw [map_prod]
      exact prod_le_one (fun i _ => small (w i))
    have sim : IsSimulatedBy k (piece c) k m := by
      refine .of_eq fun s near => ?_
      obtain ⟨t, supp, same⟩ := near v
      have hs : τ s = τ t := prod_congr rfl fun i _ => known _ _ (same i)
      have ht : τ t = c := by
        by_contra ht
        exact (Function.mem_support.1 supp) (by simp [piece, ht])
      simp [piece, hs, ht]
    rw [classOf_smul, Functional.apply_add, ← Functional.apply_nsmul, ← classOf_pow]
    apply (mul_le_of_le_one_left ((F.comap y).nonneg _) ?_).trans
    · exact (F.comap y).isAsympMonotone.monotone sim.classOf_le
    · exact ((F.comap y).apply_scalar_le c).trans (by exact_mod_cast hc')
  have decomp : (fun s : Fin n → Ω => ∏ i, f (s i) * μ (s i)) =
      ∑ c ∈ types, c • piece c := by
    funext s
    rw [Finset.sum_apply, sum_eq_single_of_mem (τ s) (mem_image_of_mem τ (mem_univ s))]
    · simp [piece, m, τ, prod_mul_distrib]
    · intro c _ h
      simp [piece, Ne.symm h]
  rw [← Functional.apply_nsmul, ← classOf_pow, decomp]
  apply (F.apply_sum_le y types (μ := fun c => c • piece c)
    (pow_nonneg ((F.comap y).nonneg _) n) cap).trans
  rw [zero_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2
    (mul_le_mul_of_nonneg_left few (F.ghzRate_nonneg _))) (pow_nonneg ((F.comap y).nonneg _) n)

end V88.Local
