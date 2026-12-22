import V88.Local

/-!
Arbitrary integral local matrices under the actual Functional rules.
The output can keep all samples labelled by the old word and the new index.
The old local index is forgotten. Identical remaining tuples may then be summed.
-/

open Tensor TensorClass Partitions Real

noncomputable section

namespace V88.Local

variable {K Ω V P J : Type} [ValuedSeminormedRing K] [Fintype Ω] [Fintype V]
    [Nonempty V] [Fintype J] (F : Functional K P) (y : V → P)
    {κ : Partitions V Ω} {μ : Ω → K}

/-- At slot v give the new basis index, elsewhere keep the old information. -/
@[instance_reducible] def replaceAt (κ : Partitions V Ω) (v : V) (J : Type) :
    Partitions V (Ω × J) := by
  classical
  exact fun w => if w = v then Setoid.ker Prod.snd else (κ w).comap Prod.fst

/-- Each column is a function of the old part at v. -/
theorem matrix (v : V) (M : Ω → J → K) (small : ∀ s j, abv K (M s j) ≤ 1)
    (known : ∀ s t, κ v s t → M s = M t) :
    F.comap y (classOf (replaceAt κ v J) (fun p => M p.1 p.2 * μ p.1)) ≤
      F.comap y (classOf κ μ) := by
  classical
  let k := κ.prod (Partitions.single J v)
  let m := μ ⊠ (1 : J → K)
  let f (s : Ω × J) := M s.1 s.2
  have hf : ∀ s t, k v s t → f s = f t := by
    rintro s t ⟨a,b⟩
    have e : s.2 = t.2 := Partitions.push_apply.1 b () rfl
    unfold f
    rw [known _ _ a, e]
  have refine : k ≤ replaceAt κ v J := by
    intro w s t h
    by_cases hw : w = v
    · subst w
      have eq : replaceAt κ v J v = Setoid.ker Prod.snd := by simp [replaceAt]
      rw [eq]
      exact Partitions.push_apply.1 h.2 () rfl
    · have eq : replaceAt κ v J w = (κ w).comap Prod.fst := by simp [replaceAt, hw]
      rw [eq]
      exact h.1
  have one : F.comap y (classOf (Partitions.single J v) (1 : J → K)) ≤ 1 :=
    (F.comap y).le_one_of_rel
      (single_isAsympRestriction_scalar_one (κ := (⊥ : Partitions Unit J)) (by simp) v)
  have hc : F.comap y (classOf k m) ≤ F.comap y (classOf κ μ) := by
    unfold k m
    rw [classOf_prod, Functional.apply_add]
    exact mul_le_of_le_one_right ((F.comap y).nonneg _) one
  have h := (multiply F y (μ := m) v f (fun p => small _ _) hf).trans hc
  have eq : (fun p : Ω × J => M p.1 p.2 * μ p.1) = fun p => f p * m p := by
    ext p
    simp [f,m]
  rw [eq]
  exact ((F.comap y).isAsympMonotone.monotone (IsSimulatedBy.of_le refine).classOf_le).trans h

end V88.Local
