import V87.Wires
open Function Discrete Finset ModP ModP.CenteredFamily CatZeroCone
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open OAI.NumberTheory.Transcendence.PeriodBounds
open scoped NNReal RealInnerProductSpace Alphabet

namespace V87.Families
noncomputable section
set_option linter.concreteInstances false

variable [Digit] {X : Type*} [CatZeroCone X] [EntropyCone X]
  {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]

open State

def left (x : State X (A × B)) : State X A :=
  ⟨x.get.map Prod.fst isBalanced_fst⟩

def right (x : State X (A × B)) : State X B :=
  ⟨x.get.map Prod.snd isBalanced_snd⟩

def exchange (A B : Type) : Equiv.Perm ((A × B) × (A × B)) :=
  let f := fun q : (A × B) × (A × B) => ((q.2.1,q.1.2),(q.1.1,q.2.2))
  ⟨f, f, fun _ => rfl, fun _ => rfl⟩

omit [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D] in
private theorem regroup (a : State X A) (b : State X B) (c : State X C) (d : State X D) :
    run (Equiv.prodProdProdComm ..) ((a ⊠ b) ⊠ (c ⊠ d)) = (a ⊠ c) ⊠ (b ⊠ d) := by
  let e : (A ◇ B) ◇ (C ◇ D) ⇝ (A ◇ C) ◇ (B ◇ D) :=
    assocG ⨟ (idG ⨷ (invG assocG ⨟ (swapG ⨷ idG) ⨟ assocG)) ⨟ invG assocG
  change run e _ = _
  unfold e
  rw [run_seq, run_assoc, run_seq, run_par, run_id, run_seq, run_inv_assoc, run_seq, run_par,
      run_swap, run_id, run_assoc, run_inv_assoc]

omit [Alphabet A] [Alphabet B] in
theorem exchange_prod (a : State X A) (b : State X B) (c : State X A) (d : State X B) :
    run (exchange A B) ((a ⊠ b) ⊠ (c ⊠ d)) = (c ⊠ b) ⊠ (a ⊠ d) := by
  let u : (A ◇ B) ◇ (A ◇ B) ⇝ (A ◇ A) ◇ (B ◇ B) := Equiv.prodProdProdComm A B A B
  let v : (A ◇ A) ◇ (B ◇ B) ⇝ (A ◇ B) ◇ (A ◇ B) := Equiv.prodProdProdComm A A B B
  change run (u ⨟ (swapG ⨷ idG) ⨟ v) _ = _
  rw [run_seq, run_seq]
  unfold u v
  rw [regroup, run_par, run_swap, run_id, regroup]

/-- Crossing the copies makes the first register a product, even for
two arbitrary, potentially different joint states. -/
theorem first_exchange (x y : State X (A × B)) :
    left (run (exchange A B) (x ⊠ y)) = left y ⊠ right x := by
  apply get_injective
  change ((run (exchange A B) (x ⊠ y)).get.map _ isBalanced_fst) = _
  rw [run_get, pack_get]
  let e := (exchange A B).symm.trans (Equiv.prodComm _ _)
  have he := IsBalanced.of_bijective e.bijective
  have cmp := map_comp_comap (x := y.get.prod x.get)
    ((isBalanced_fst (α := A) (β := B)).prodMap (isBalanced_snd (α := A) (β := B))) he
  rw [CenteredFamily.map_prod isBalanced_fst isBalanced_snd] at cmp
  have sw : (y.get.prod x.get).comap e he = (x.get.prod y.get).comap (exchange A B).symm
      (.of_bijective (exchange A B).symm.bijective) := by
    simp only [CenteredFamily.prod, comap_add, comap_comap]
    exact coneAdd_comm _ _
  rw [sw] at cmp
  exact cmp

def motion (x : State X (A × B)) : ℝ :=
  dist (x ⊠ x) (run (exchange A B) (x ⊠ x))

theorem left_short (x y : State X (A × B)) :
    dist (left x) (left y) ≤ dist x y := by
  rw [distance, distance x]
  exact dist_map_le x.get y.get _ _

theorem motion_lower (x : State X (A × B)) :
    dist x (left x ⊠ right x) ≤ motion x := by
  have h := left_short (x ⊠ x) (run (exchange A B) (x ⊠ x))
  have p : left (x ⊠ x) = x := get_injective (map_fst_prod (x := x.get) (x' := x.get))
  rw [first_exchange, p] at h
  exact h

omit [Alphabet A] [Alphabet B] in
theorem motion_upper (x : State X (A × B)) (a : State X A) (b : State X B) :
    motion x ^ 2 ≤ 8 * dist x (a ⊠ b) ^ 2 := by
  let z := (a ⊠ b) ⊠ (a ⊠ b)
  have fixed : run (exchange A B) z = z := exchange_prod ..
  have h := dist_triangle (x ⊠ x) z (run (exchange A B) (x ⊠ x))
  rw [dist_comm z, ← fixed, dist_run, fixed] at h
  have h' := pow_le_pow_left₀ dist_nonneg h 2
  rw [← two_mul, mul_pow, show z = (a ⊠ b) ⊠ (a ⊠ b) from rfl, sq_pack] at h'
  unfold motion
  linarith

theorem motion_zero (x : State X (A × B)) :
    motion x = 0 ↔ ∃ a : State X A, ∃ b : State X B, x = a ⊠ b := by
  constructor
  · intro h
    exact ⟨_, _, dist_le_zero.mp ((motion_lower x).trans_eq h)⟩
  · rintro ⟨a,b,rfl⟩
    rw [motion, exchange_prod, dist_self]

end
end V87.Families
