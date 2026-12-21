import V87.Register
open Function Discrete Finset ModP ModP.CenteredFamily CatZeroCone
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open OAI.NumberTheory.Transcendence.PeriodBounds
open scoped NNReal RealInnerProductSpace Alphabet

open OAI.NumberTheory.Transcendence.Schanuel.CAT

namespace V87.Families
noncomputable section
set_option linter.concreteInstances false

variable [Digit] {X : Type*} [CatZeroCone X] [EntropyCone X]
  {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]

open State

theorem shift_shift (x : State X A) (s t : ℝ≥0) :
    shift (shift x s) t = shift x (s + t) :=
  get_injective (coneAdd_smul_coneAdd_smul x.get _ s t)

theorem shift_speed (x : State X A) (s t : ℝ≥0) :
    dist (shift x s) (shift x t) ^ 2 = ((s : ℝ) - t) ^ 2 * Schanuel.width A := by
  suffices rise : ∀ u : ℝ≥0, dist (shift x u) x ^ 2 = (u : ℝ)^2 * Schanuel.width A by
    rcases le_total s t with h | h
    · obtain ⟨u, rfl⟩ := exists_add_of_le h
      rw [add_comm, ← shift_shift, shift_dist, dist_comm, rise]
      push_cast
      ring
    · obtain ⟨u, rfl⟩ := exists_add_of_le h
      rw [add_comm, ← shift_shift, shift_dist, rise]
      push_cast
      ring
  intro u
  let := Fintype.ofFinite A
  rw [dist_comm, distance]
  change dist x.get (x.get ∔ u • 1) ^ 2 = _
  rw [dist_self_coneAdd, CatZeroCone.norm_smul, mul_pow, norm_one_sq, Schanuel.width,
      Nat.card_eq_fintype_card]

/-- Hypotheses on an embedding into an actual Arena. The existence
argument by completion and harmonic disks is in the companion note.
Only the consequences of such an embedding are asserted in Lean. -/
structure Extension (X : Type*) [CatZeroCone X] [EntropyCone X] (R : Arena) where
  send {U : Type} : State X U → R U
  iso (U : Type) : Isometry (send (U := U))
  pair {U V : Type} (x : State X U) (y : State X V) : send (x ⊠ y) = send x ⊠ send y
  act {U V : Type} (e : U ≃ V) (x : State X U) : send (run e x) = run e (send x)
  route {U α : Type} [Alphabet U] (f : U → α) (t : ℝ≥0) :
    send (read X f t) = R.read f t

namespace Extension

variable {R : Arena} (e : Extension X R)
  {α β : Type}

def emit (A : Type) [Alphabet A] (x : CenteredFamily X A) : R A := e.send ⟨x⟩

theorem emit_iso (A : Type) [Alphabet A] : Isometry (e.emit A) :=
  Isometry.of_dist_eq fun _ _ => ((e.iso A).dist_eq _ _).trans (distance _ _)

/-- The signed wire entropy is determined on every old state. -/
theorem entropy (x : State X A) (f : A → α) :
    Arena.entropy (e.send x) f = -⟪x.get, infoComp X f⟫ := by
  have hi : IsNormPreservingContraction (id : CenteredFamily X A → _) :=
    ⟨fun _ => rfl, fun _ _ => le_rfl⟩
  have ray : R.readRay f = (movedRay hi 0 (infoComp X f)).map (e.emit_iso A) := by
    apply Ray.ext
    intro t
    change R.read f t = e.emit A (0 ∔ t • id (infoComp X f))
    rw [zero_coneAdd, ← e.route]
    rfl
  change (R.readRay f).bus (e.emit A x.get) = _
  rw [ray, Ray.bus_map, movedRay_bus, CatZeroCone.inner_zero_right, zero_sub, inner_comm]
  rfl

theorem length (x : State X A) : R.length (e.send x) = ⟪x.get, 1⟫ := by
  rw [Arena.length_def, ← R.readRay_id]
  exact (neg_eq_iff_eq_neg.mpr (e.entropy x id))

theorem defect [AddCommGroup B] (f : A → B) (x : State X A) (y : State X B) :
    Arena.defect f (e.send x) (e.send y) =
      ⟪y.get, 1⟫ - ⟪x.get.prod y.get, infoComp X (fun p : A × B => p.2 - f p.1)⟫ := by
  rw [Arena.defect, ← e.pair, e.entropy, e.length, pack_get, sub_eq_neg_add]

omit [Alphabet A] [Alphabet B] in
theorem displacement [AddCommGroup B] (f : A → B) (x : State X A) (y : State X B) :
    Arena.displacement f (e.send x) (e.send y) =
      dist (run (PeriodBounds.shear f) (x ⊠ y)) (x ⊠ y) := by
  rw [Arena.displacement, ← e.pair, ← e.act, (e.iso _).dist_eq]

open NumberField IsDedekindDomain FiltrationCone

variable {L : Type} [Field L] [NumberField L] {Z : FiltrationCone L}
  (P : HeightOneSpectrum (𝓞 L)) {E : SampleSpace → A}

theorem exact_at_prime (j : Extension Z R) (u : Uniform E) (f : A → α) (g : A → β) :
    - Arena.entropy (R.read f 1) g =
      P.pairing.pair (info Z (f ∘ E)) (info Z (g ∘ E)) := by
  rw [pairing_info_eq, ← infoComp_apply _ u, ← infoComp_apply _ u, inner_apply,
      ← NNReal.coe_one, ← j.route, j.entropy, neg_neg]
  change ⟪(1 : ℝ≥0) • infoComp Z f, _⟫ = _
  rw [one_smul]

end Extension
end
end V87.Families
