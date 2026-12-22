import V87.Signal

open Function Finset Real Discrete
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open OAI.NumberTheory.Transcendence.Schanuel.CAT
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open scoped NNReal Alphabet

namespace V87.Wire
open V87.Shear

set_option linter.concreteInstances false

variable [Digit] (A : Arena) {Ω B α : Type} [Alphabet Ω] [Alphabet B]

private theorem right_at {t : ℝ} (ht : 0 ≤ t) :
    A.read (Prod.snd : Ω × B → B) t =
      A.read (fun _ : Ω => ()) t ⊠ A.read (id : B → B) t := by
  let f := (Prod.snd : Ω × B → B)
  let g := Prod.map (fun _ : Ω => ()) (id : B → B)
  have a : Refines f g := fun _ _ e => Prod.ext rfl e
  have b : Refines g f := fun _ _ e => congrArg (fun z : Unit × B => z.2) e
  have d := A.dist_read_of_refines a ht
  rw [shannon_eq a b, sub_self, mul_zero] at d
  rw [← A.read_pair _ _ ht]
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp d)

private theorem bus_right (x : A Ω) (t : ℝ≥0) :
    (A.readRay (Prod.snd : Ω × B → B)).bus (x ⊠ A.read id (t : ℝ)) = -t * width B := by
  let l := A.readRay (fun _ : Ω => ())
  let r := A.readRay (id : B → B)
  have same : A.readRay (Prod.snd : Ω × B → B) = l.pack r :=
    Ray.ext fun s => right_at A s.2
  have empty : l.bus x = 0 := by
    have le := l.bus_sub_le x (l 0)
    have ge := l.bus_sub_le (l 0) x
    have sp : l.speed = 0 := by simp [l, shannon_const]
    rw [l.bus_ray, sp] at le ge
    linarith
  rw [same]
  change (l.pack r).bus (x ⊠ r t) = _
  rw [Ray.bus_pack, empty, zero_add, Ray.bus_ray, show r.speed ^ 2 = width B from
    by rw [show r = A.readRay (id : B → B) from rfl, Arena.readRay_speed, sq_sqrt (shannon_nonneg _),
      shannon_id]]

variable [AddCommGroup B] (f : Ω → B) (g : Ω → α)

private theorem still :
    run (shear f) (A.read g 1 ⊠ A.read (id : B → B) 0) =
      A.read g 1 ⊠ A.read (id : B → B) 0 := by
  have empty : A.read (id : B → B) 0 = A.read (fun _ : B => ()) 1 := by
    have d := A.dist_read_sq (fun _ : B => ()) (s := 0) (t := 1) le_rfl zero_le_one
    rw [A.read_zero, shannon_const, mul_zero] at d
    rw [A.read_zero]
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp d)
  rw [empty, ← left, A.run_read _ _ zero_le_one]
  rfl

/-- The state displacement is exactly the distance between two finite readings. -/
theorem movement :
    Arena.displacement f (A.read g 1) (A.read (id : B → B) 1) =
      dist (A.read (before g : Ω × B → α × B) 1) (A.read (after f g) 1) := by
  have xr : A.read (before g : Ω × B → α × B) 1 = A.read g 1 ⊠ A.read id 1 :=
    A.read_pair _ _ (show (0 : ℝ) ≤ 1 from zero_le_one)
  have yr : run (shear f) (A.read (after f g) 1) = A.read (before g) 1 := by
    rw [A.run_read _ _ zero_le_one]
    simp [after, comp_assoc]
  rw [Arena.displacement, ← xr, ← yr, dist_run]

/-- At these product states the upstream defect is the increase in the
Busemann function at the moved point. -/
private theorem defect_change :
    let x := A.read g 1 ⊠ A.read (id : B → B) 1
    let r := A.readRay (Prod.snd : Ω × B → B)
    Arena.defect f (A.read g 1) (A.read (id : B → B) 1) =
      r.bus (run (shear f) x) + width B := by
  intro x r
  let h := isometry_run (X := A.S) (shear f)
  have ray : (A.readRay (target f)).map h = r := by
    apply Ray.ext
    intro t
    change run (shear f) (A.read (target f) t) = A.read Prod.snd t
    refine (A.run_read (shear f) (target f) t.2).trans ?_
    have same : target f ∘ (shear f).symm = Prod.snd := by ext; simp [target]
    rw [same]
    rfl
  rw [← ray, Ray.bus_map, Arena.defect, Arena.length_read _ _ zero_le_one, shannon_id, one_mul]
  rfl

/-- Upper side of the displacement estimate at unit-amplitude readings.
It follows directly from the evolution inequality on the reading ray. -/
theorem defect_upper :
    Arena.displacement f (A.read g 1) (A.read (id : B → B) 1) ^ 2 ≤
      2 * Arena.defect f (A.read g 1) (A.read (id : B → B) 1) := by
  let x := A.read g 1 ⊠ A.read (id : B → B) 1
  let p := A.read g 1 ⊠ A.read (id : B → B) 0
  let z := run (shear f) x
  let r := A.readRay (Prod.snd : Ω × B → B)
  have sp : r.speed ^ 2 = width B := by
    rw [show r = A.readRay (Prod.snd : Ω × B → B) from rfl, Arena.readRay_speed,
      sq_sqrt (shannon_nonneg _)]
    let := Fintype.ofFinite Ω
    let := Fintype.ofFinite B
    rw [shannon_eq_entropy, isBalanced_snd.entropy_eq, Schanuel.width, Nat.card_eq_fintype_card]
  have px : dist p x ^ 2 = width B := by
    unfold p x
    rw [sq_pack, dist_self, A.dist_read_sq _ le_rfl zero_le_one, shannon_id]
    ring
  have pz : dist p z ^ 2 = width B := by
    have fix : run (shear f) p = p := still A f g
    unfold z
    rw [← fix, dist_run, px]
  have bx : r.bus x = -width B := by simpa using bus_right A (A.read g 1) (B := B) 1
  have bp : r.bus p = 0 := by simpa [p, r] using bus_right A (A.read g 1) (B := B) 0
  have flow : x = r.flow 1 p := by
    apply Ray.eq_flow
    · rw [NNReal.coe_one, one_mul]
      exact le_of_sq_le_sq (px.trans sp.symm).le r.speed_nonneg
    · rw [NNReal.coe_one, sp, bx, bp]; linarith
  have le := r.evi 1 p z
  rw [← flow, pz, bp, NNReal.coe_one, one_mul, sp, dist_comm x z] at le
  rw [defect_change]
  change dist z x ^ 2 ≤ 2 * (r.bus z + width B)
  linarith

theorem cost_upper :
    Arena.defect f (A.read g 1) (A.read (id : B → B) 1) ≤
      √(width B) * Arena.displacement f (A.read g 1) (A.read (id : B → B) 1) := by
  let r := A.readRay (Prod.snd : Ω × B → B)
  let x := A.read g 1 ⊠ A.read (id : B → B) 1
  have bx : r.bus x = -width B := by simpa using bus_right A (A.read g 1) (B := B) 1
  have sp : r.speed = √(width B) := by
    let := Fintype.ofFinite Ω
    let := Fintype.ofFinite B
    unfold r
    rw [Arena.readRay_speed, shannon_eq_entropy, isBalanced_snd.entropy_eq, Schanuel.width,
      Nat.card_eq_fintype_card]
  have le := r.bus_sub_le (run (shear f) x) x
  rw [bx, sub_neg_eq_add, sp] at le
  rw [defect_change]
  exact le

end V87.Wire
