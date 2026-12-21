import V88.Scalar

/-!
Comparison on constant arrays propagates to products of locally known
weights. Coefficients and even their ambient rings can differ. The tensor
without the extra weights is defined over a common ring A.
-/

open Tensor TensorClass Partitions Real Finset Discrete
open Fintype (card)

noncomputable section

namespace V88.Value

variable {A K L Ω V P J : Type} [CommRing A] [ValuedSeminormedRing K]
    [ValuedSeminormedRing L] [Fintype Ω] [Fintype V] [Nonempty V] [Fintype J]
    (a : A →+* K) (b : A →+* L) (F : Functional K P) (G : Functional L P)

omit [Nonempty V] in
theorem samples (old : ∀ t, F (TensorClass.map a t) ≤ G (TensorClass.map b t))
    (y : V → P) (κ : Partitions V Ω) (μ : Ω → A) :
    F.comap y (classOf κ (a ∘ μ)) ≤ G.comap y (classOf κ (b ∘ μ)) := by
  simpa only [map_push, map_classOf, Functional.apply_push_eq_comap] using
    old (TensorClass.push y (classOf κ μ))

/-- The factor indexed by j is known at slot v j. The two sides need
only satisfy scalar dominance at each sample. -/
theorem visible_le (old : ∀ t, F (TensorClass.map a t) ≤ G (TensorClass.map b t))
    (y : V → P) (κ : Partitions V Ω) (μ : Ω → A) (v : J → V)
    (f : J → Ω → K) (g : J → Ω → L)
    (known : ∀ j s t, κ (v j) s t → f j s = f j t ∧ g j s = g j t)
    (small : ∀ s, abv K (∏ j, f j s) ≤ abv L (∏ j, g j s)) :
    F.comap y (classOf κ (fun s => (∏ j, f j s) * a (μ s))) ≤
      G.comap y (classOf κ (fun s => (∏ j, g j s) * b (μ s))) := by
  classical
  refine le_of_forall_pow_le_pow_mul_exp (c := 0)
    (d := F.ghzRate y * card Ω) ((G.comap y).nonneg _) fun n _ => ?_
  let τ (s : Fin n → Ω) (j : J) := ((∏ i, f j (s i)), (∏ i, g j (s i)))
  have inv (σ : Equiv.Perm (Fin n)) (s : Fin n → Ω) : τ (σ • s) = τ s := by
    funext j
    exact Prod.ext (Equiv.prod_comp σ.symm (fun i => f j (s i)))
      (Equiv.prod_comp σ.symm (fun i => g j (s i)))
  let types := univ.image τ
  let k := Partitions.pi fun _ : Fin n => κ
  let m (s : Fin n → Ω) := ∏ i, μ (s i)
  let piece (c : J → K × L) (s : Fin n → Ω) := if τ s = c then m s else 0
  let R (s : Fin n → Ω) := ∏ i, (∏ j, g j (s i)) * b (μ (s i))
  let C (c : J → K × L) := ∏ j, (c j).1
  let D (c : J → K × L) := ∏ j, (c j).2
  have few : log #types ≤ card Ω * log (n + 1) := by
    simpa using log_natCast_le_log_natCast (card_image_le_of_smul inv)
  have cap (c : J → K × L) (hc : c ∈ types) :
      F.comap y (classOf k (C c • (a ∘ piece c))) ≤
        G.comap y (classOf κ (fun s => (∏ j, g j s) * b (μ s))) ^ n := by
    have bd : (abv K (C c) : ℝ) ≤ abv L (D c) := by
      obtain ⟨w, _, rfl⟩ := mem_image.1 hc
      change (abv K (∏ j, ∏ i, f j (w i)) : ℝ) ≤ abv L (∏ j, ∏ i, g j (w i))
      rw [prod_comm, prod_comm (f := fun j i => g j (w i)), map_prod, map_prod]
      exact_mod_cast prod_le_prod (fun i _ => small (w i))
    have sim : IsSimulatedBy k (D c • (b ∘ piece c)) k R := by
      refine .of_eq fun s near => ?_
      have hs : τ s = c := by
        funext j
        obtain ⟨t, supp, same⟩ := near (v j)
        have ht : τ t = c := by
          by_contra ht
          exact (Function.mem_support.1 supp) (by simp [piece, ht])
        rw [← ht]
        apply Prod.ext <;> simp only [τ]
        · exact (prod_congr rfl fun i _ => (known j _ _ (same i)).1)
        · exact (prod_congr rfl fun i _ => (known j _ _ (same i)).2)
      rw [Pi.smul_apply, Function.comp_apply, show piece c s = m s by simp [piece, hs],
        smul_eq_mul, ← hs]
      simp only [D, τ, m, R, map_prod, prod_mul_distrib]
      rw [prod_comm]
    rw [classOf_smul, Functional.apply_add, scalar_eq, ← Functional.apply_nsmul,
      ← classOf_pow]
    refine le_trans ?_ ((G.comap y).isAsympMonotone.monotone sim.classOf_le)
    rw [classOf_smul, Functional.apply_add, scalar_eq]
    exact mul_le_mul bd (samples a b F G old y k (piece c)) ((F.comap y).nonneg _)
      (NNReal.coe_nonneg _)
  have decomp : (fun s : Fin n → Ω => ∏ i, (∏ j, f j (s i)) * a (μ (s i))) =
      ∑ c ∈ types, C c • (a ∘ piece c) := by
    funext s
    rw [Finset.sum_apply, sum_eq_single_of_mem (τ s) (mem_image_of_mem τ (mem_univ s))]
    · simp [C, τ, piece, m, prod_mul_distrib, prod_comm (s := (univ : Finset J))]
    · intro c _ h
      simp [piece, Ne.symm h]
  rw [← Functional.apply_nsmul, ← classOf_pow, decomp]
  apply (F.apply_sum_le y types (μ := fun c => C c • (a ∘ piece c))
    (pow_nonneg ((G.comap y).nonneg _) n) cap).trans
  rw [zero_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2
    (mul_le_mul_of_nonneg_left few (F.ghzRate_nonneg _))) (pow_nonneg ((G.comap y).nonneg _) n)

end V88.Value
