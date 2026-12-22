import V87.Extension
open Function Discrete Finset ModP ModP.CenteredFamily CatZeroCone
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open OAI.NumberTheory.Transcendence.PeriodBounds
open scoped NNReal RealInnerProductSpace Alphabet

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
namespace V87.Families
noncomputable section
set_option linter.concreteInstances false

variable [Digit] {X : Type*} [CatZeroCone X] [EntropyCone X]
  {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]

open State

variable {α β : Type}

section

/-- The order on arbitrary AAC families is exactly the metric gate
test in the OAI circuit. This statement needs no extension hypothesis. -/
theorem along [AddCommGroup B] (f : A → B) (x : State X A) (y : State X B) (δ : ℝ) :
    LeAlong f y.get x.get δ ↔ dist (run (PeriodBounds.shear f) (x ⊠ y)) (x ⊠ y) ≤ δ := by
  rw [leAlong_iff_dist, ← dist_run swapG (run _ _) (x ⊠ y), run_swap, distance, run_get, run_get,
      pack_get, pack_get]
  have e : (y.get.prod x.get).comap _ (isBalanced_shear f) =
      ((x.get.prod y.get).comap _ (IsBalanced.of_bijective (PeriodBounds.shear f).symm.bijective)).comap
        _ (IsBalanced.of_bijective (Equiv.prodComm A B).symm.bijective) := by
    simp only [CenteredFamily.prod, comap_add, comap_comap]
    exact coneAdd_comm _ _
  rw [e]

theorem Extension.along_iff {R : Arena} (e : Extension X R) [AddCommGroup B]
    (f : A → B) (x : State X A) (y : State X B) (δ : ℝ) :
    LeAlong f y.get x.get δ ↔ Arena.displacement f (e.send x) (e.send y) ≤ δ := by
  rw [along, e.displacement]

end

omit [Digit] in
/-- An elementary upper bound through a joint reading. -/
private theorem via_joint {P : Type*} [MetricSpace P] {x y j : P} {r a b : ℝ}
    (l : dist j x ^ 2 = r - a) (u : dist j y ^ 2 = r - b) :
    dist x y ^ 2 ≤ 2 * (2 * r - a - b) := by
  have cmp := pow_le_pow_left₀ dist_nonneg (dist_triangle x j y) 2
  rw [dist_comm x j] at cmp
  linarith only [cmp, l, u, sq_nonneg (dist j x - dist j y)]

variable (X)

/-- Direct comparison for every pair, with no supplied map into R.
In particular the zero-distance relations agree. -/
theorem compare_sq (R : Arena) (f : A → α) (g : A → β) :
    let a := dist (read X f 1) (read X g 1) ^ 2
    let b := dist (R.read f 1) (R.read g 1) ^ 2
    a ≤ 2*b ∧ b ≤ 2*a := by
  dsimp only
  let j := f ⊔ᵣ g
  have jf : Refines j f := .fst
  have jg : Refines j g := .snd
  have ra := dist_read_of_refines X jf 1
  have rb := dist_read_of_refines X jg 1
  have oa := R.dist_read_of_refines jf zero_le_one
  have ob := R.dist_read_of_refines jg zero_le_one
  simp only [NNReal.coe_one, one_pow, one_mul] at ra rb oa ob
  have low := lower_unif X f g
  rw [Law.CE, Law.CE, Law.H_pair_comm (unif A) g f] at low
  change shannon j - shannon g + (shannon j - shannon f) ≤ _ at low
  have a : dist (read X f 1) (read X g 1) = dist (infoComp X f) (infoComp X g) := by
    rw [distance]
    change dist ((1 : ℝ≥0) • infoComp X f) ((1 : ℝ≥0) • infoComp X g) = _
    rw [one_smul, one_smul]
  rw [← a] at low
  have w := Wire.lower R f g
  change 2 * shannon j - shannon f - shannon g ≤ _ at w
  constructor
  · linarith only [via_joint ra rb, w]
  · linarith only [via_joint oa ob, low]

theorem read_one (f : A → α) : (read X f 1).get = infoComp X f :=
  one_smul ℝ≥0 _

/-- Two-sided comparison on arbitrary, possibly unbalanced input
and output statistics, with a completely separate choice of Arena. -/
theorem shear_sq [AddCommGroup B] (R : Arena) (f : A → B) (g : A → α) (k : B → β) :
    let x := read X g 1 ⊠ read X k 1
    let d := dist (run (PeriodBounds.shear f) x) x
    let d' := Arena.displacement f (R.read g 1) (R.read k 1)
    d ^ 2 ≤ 2 * d' ^ 2 ∧ d' ^ 2 ≤ 2 * d ^ 2 := by
  intro x d d'
  unfold d d' x
  rw [Arena.displacement, ← read_pair, ← R.read_pair _ _ zero_le_one, run_read,
      R.run_read _ _ zero_le_one]
  exact compare_sq X R _ _

/-- Zero tolerance in the AAC order gives a fixed-state test in
every Arena. The result holds for two arbitrary input statistics. -/
theorem order_iff [AddCommGroup B] (R : Arena) (f : A → B) (g : A → α) (k : B → β) :
    LeAlong f (infoComp X k) (infoComp X g) ↔
    Arena.displacement f (R.read g 1) (R.read k 1) = 0 := by
  rw [← read_one X k, ← read_one X g, along]
  obtain ⟨a,b⟩ := shear_sq X R f g k
  constructor
  · intro h
    rw [dist_le_zero.mp h, dist_self] at b
    nlinarith
  · intro h
    rw [h] at a
    nlinarith

theorem order_defect [AddCommGroup B] (R : Arena) (f : A → B) (g : A → α) :
    LeAlong f (1 : CenteredFamily X B) (infoComp X g) ↔
    Arena.defect f (R.read g 1) (R.read (id : B → B) 1) = 0 := by
  rw [Wire.defect_zero_iff, ← Wire.displacement_zero_iff R f g]
  exact order_iff X R _ _ _

end
end V87.Families
