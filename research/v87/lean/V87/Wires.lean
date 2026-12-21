import V87.Agreement
open Function Discrete Finset ModP ModP.CenteredFamily CatZeroCone
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open OAI.NumberTheory.Transcendence.PeriodBounds
open scoped NNReal RealInnerProductSpace Alphabet

/-!
Use centered families on admissible registers and the empty metric
space on other types, as in PeriodBounds. The maps below have values
in the actual OAI circuit classes. The input is any AAC entropy cone.
-/

namespace V87.Families
noncomputable section
set_option linter.concreteInstances false

variable [Digit] {X : Type*} [CatZeroCone X] [EntropyCone X]
  {A B C D : Type}

structure State (X : Type*) [CatZeroCone X] [EntropyCone X] (A : Type) where
  [alphabet : Alphabet A]
  value : CenteredFamily X A

namespace State

def get [Alphabet A] (x : State X A) : CenteredFamily X A := x.value

theorem get_injective [Alphabet A] : Injective (get (A := A) (X := X)) := by
  rintro ⟨x⟩ ⟨y⟩ h
  change x = y at h
  cases h
  rfl

instance : MetricSpace (State X A) := by
  classical
  by_cases h : Alphabet A
  · exact MetricSpace.induced get get_injective inferInstance
  · refine MetricSpace.induced (fun _ => ()) ?_ inferInstance
    intro x
    exact (h x.alphabet).elim

theorem distance [Alphabet A] (x y : State X A) :
    dist x y = dist x.get y.get := by
  classical
  unfold instMetricSpace
  rw [dite_eq_left (inferInstance : Alphabet A)]
  rfl

instance : CompleteSpace (State X A) := by
  by_cases h : Alphabet A
  · let e : State X A ≃ᵢ CenteredFamily X A :=
      { toFun := get
        invFun := fun x => ⟨x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        isometry_toFun := Isometry.of_dist_eq fun a b => (distance a b).symm }
    exact e.completeSpace
  · let : IsEmpty (State X A) := ⟨fun x => h x.alphabet⟩
    infer_instance

instance : Schanuel.CAT.Space (State X A) where
  segment x y t := by
    let := x.alphabet
    obtain ⟨c, hc⟩ := (catSpace _).segment x.get y.get t
    refine ⟨⟨c⟩, ?_⟩
    intro z
    simp only [distance]
    exact hc z.get

def act (e : A ≃ B) (x : State X A) : State X B :=
  letI := x.alphabet
  letI := Alphabet.of_equiv e
  ⟨x.get.comap e.symm (IsBalanced.of_bijective e.symm.bijective)⟩

def combine (x : State X A) (y : State X B) : State X (A × B) :=
  letI := x.alphabet
  letI := y.alphabet
  ⟨x.get.prod y.get⟩

theorem act_get [Alphabet A] [Alphabet B] (e : A ≃ B) (x : State X A) :
    (act e x).get = x.get.comap e.symm (IsBalanced.of_bijective e.symm.bijective) := rfl

theorem combine_get [Alphabet A] [Alphabet B] (x : State X A) (y : State X B) :
    (combine x y).get = x.get.prod y.get := rfl

end State

open State

private theorem assoc [Alphabet A] [Alphabet B] [Alphabet C]
    (x : CenteredFamily X A) (y : CenteredFamily X B) (z : CenteredFamily X C) :
    ((x.prod y).prod z).comap (Equiv.prodAssoc A B C).symm
      (.of_bijective (Equiv.prodAssoc A B C).symm.bijective) = x.prod (y.prod z) := by
  obtain ⟨E, U, h⟩ := exists_uniform_pair A (B × C)
  let F := Prod.fst ∘ U
  let G := Prod.snd ∘ U
  have fg : Uniform (Discrete.pair F G) := h.snd
  have full : Uniform (Discrete.pair (Discrete.pair E F) G) :=
    h.comp (IsBalanced.of_bijective (Equiv.prodAssoc A B C).symm.bijective)
  apply eq_of_apply_eq (Discrete.pair E U)
  rw [comap_apply _ _ _ h, CenteredFamily.prod_pair h]
  change ((x.prod y).prod z) (Discrete.pair (Discrete.pair E F) G) =
    x E ∔ (y.prod z) (Discrete.pair F G)
  rw [CenteredFamily.prod_pair full, CenteredFamily.prod_pair full.fst,
      CenteredFamily.prod_pair fg]
  exact h.independent.coneAdd_assoc (x.dependsOnVar h.fst)
    ((y.dependsOnVar fg.fst).mono (fun _ _ e => congrArg Prod.fst e))
    ((z.dependsOnVar fg.snd).mono (fun _ _ e => congrArg Prod.snd e))

instance wires : Wires (State X) where
  run := act
  pack := combine
  vac := ⟨0⟩
  run_id x := by
    let := x.alphabet
    apply get_injective
    exact comap_id x.get _
  run_inv e x := by
    let := x.alphabet
    let := Alphabet.of_equiv e
    apply get_injective
    simp only [invG, act_get, comap_comap, Equiv.symm_symm, Equiv.symm_comp_self, comap_id]
  run_inv' e y := by
    let := y.alphabet
    let := Alphabet.of_equiv e.symm
    apply get_injective
    simp only [invG, act_get, comap_comap, Equiv.symm_symm, Equiv.self_comp_symm, comap_id]
  run_seq e f x := by
    let := x.alphabet
    let := Alphabet.of_equiv e
    let := Alphabet.of_equiv f
    apply get_injective
    simp only [act_get, comap_comap]
    rfl
  run_par e f x y := by
    let := x.alphabet
    let := y.alphabet
    let := Alphabet.of_equiv e
    let := Alphabet.of_equiv f
    apply get_injective
    simp only [act_get, combine_get, CenteredFamily.prod, comap_add, comap_comap]
    rfl
  run_swap x y := by
    let := x.alphabet
    let := y.alphabet
    apply get_injective
    simp only [act_get, combine_get, CenteredFamily.prod, comap_add, comap_comap]
    exact coneAdd_comm _ _
  run_assoc x y z := by
    let := x.alphabet
    let := y.alphabet
    let := z.alphabet
    exact get_injective (assoc x.get y.get z.get)
  run_left x := by
    let := x.alphabet
    apply get_injective
    simp only [act_get, combine_get, CenteredFamily.prod, comap_add, comap_comap]
    change (0 : CenteredFamily X Unit).comap _ _ ∔ x.get.comap id isBalanced_id = _
    rw [comap_zero, zero_coneAdd, comap_id]
  run_right x := by
    let := x.alphabet
    apply get_injective
    simp only [act_get, combine_get, CenteredFamily.prod, comap_add, comap_comap]
    change x.get.comap id isBalanced_id ∔ (0 : CenteredFamily X Unit).comap _ _ = _
    rw [comap_zero, coneAdd_zero, comap_id]

theorem run_get [Alphabet A] [Alphabet B] (e : A ≃ B) (x : State X A) :
    (run e x).get = x.get.comap e.symm (IsBalanced.of_bijective e.symm.bijective) := rfl

theorem pack_get [Alphabet A] [Alphabet B] (x : State X A) (y : State X B) :
    (x ⊠ y).get = x.get.prod y.get := rfl

instance nice : Nice (State X) where
  sq_pack x y z w := by
    let := x.alphabet
    let := z.alphabet
    rw [distance, distance x, distance z, pack_get, pack_get, dist_prod_sq]

instance rig : IsometricGates (State X) where
  dist_run e x y := by
    let := x.alphabet
    let := Alphabet.of_equiv e
    rw [distance, distance x, run_get, run_get, dist_comap]
  dist_pack_right x y z := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simp only [sq_pack, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]

/-- Pull a swap past the projection that forgets the second copy.
The remaining state is the first marginal times the reference. -/
theorem swapped_projection [Alphabet A] [Alphabet B]
    (x : CenteredFamily X (A × B)) (y : CenteredFamily X B) :
    ((x.prod y).comap (fun q : (A × B) × B => ((q.1.1,q.2),q.1.2))
      (IsBalanced.of_bijective (show Bijective _ from
        let e := fun q : (A × B) × B => ((q.1.1,q.2),q.1.2)
        (show Involutive e from fun _ => rfl).bijective))).map _ isBalanced_fst =
      (x.map _ isBalanced_fst).prod y := by
  let e := fun q : (A × B) × B => ((q.1.1,q.2),q.1.2)
  have he := IsBalanced.of_bijective (show Involutive e from fun _ => rfl).bijective
  have cmp := map_comp_comap (x := x.prod y)
    (isBalanced_fst.prodMap (isBalanced_id (α := B))) he
  rw [CenteredFamily.map_prod isBalanced_fst isBalanced_id, CenteredFamily.map_id] at cmp
  exact cmp

theorem split_bound [Alphabet A] [Alphabet B] (x : State X (A × B)) (y : State X B) :
    dist x ((⟨x.get.map Prod.fst isBalanced_fst⟩ : State X A) ⊠ y) ≤
      dist (x ⊠ y) (run (assocG ⨟ (idG ⨷ swapG) ⨟ invG assocG) (x ⊠ y)) := by
  rw [distance, distance, run_get, pack_get, pack_get]
  have b := dist_map_le (x.get.prod y.get)
    ((x.get.prod y.get).comap _ (IsBalanced.of_bijective
      (show Involutive (fun q : (A × B) × B => ((q.1.1,q.2),q.1.2)) from
        fun _ => rfl).bijective)) _ isBalanced_fst
  rw [map_fst_prod, swapped_projection] at b
  exact b

instance saturation : Saturated (State X) where
  split {A B} x y := by
    let h : Alphabet (A × B) := x.alphabet
    let hb : Alphabet B := y.alphabet
    let ha : Alphabet A :=
      Alphabet.of_dvd (Y := A × B) (by rw [Nat.card_prod]; exact dvd_mul_right ..)
    exact ⟨_, split_bound x y⟩

end
end V87.Families
