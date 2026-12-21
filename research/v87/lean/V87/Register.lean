import V87.Swap
import V87.Readout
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

variable (X) {α β : Type}

def read (f : A → α) (t : ℝ≥0) : State X A :=
  ⟨t • infoComp X f⟩

def anchor (A : Type) [Alphabet A] (t : ℝ≥0) : State X A :=
  ⟨t • (1 : CenteredFamily X A)⟩

theorem read_id (A : Type) [Alphabet A] (t : ℝ≥0) :
    read X (id : A → A) t = anchor X A t := rfl

theorem read_zero (f : A → α) : read X f 0 = anchor X A 0 := by
  apply get_injective
  change (0 : ℝ≥0) • infoComp X f = (0 : ℝ≥0) • (1 : CenteredFamily X A)
  rw [zero_smul, zero_smul]

theorem read_pair (f : A → α) (g : B → β) (t : ℝ≥0) :
    read X (Prod.map f g) t = read X f t ⊠ read X g t := by
  have p : infoComp X (Prod.map f g) = (infoComp X f).prod (infoComp X g) := by
    obtain ⟨E, D, h⟩ := exists_uniform_pair A B
    apply eq_of_apply_eq (Discrete.pair E D)
    rw [infoComp_apply _ h, CenteredFamily.prod_pair h, infoComp_apply _ h.fst,
      infoComp_apply _ h.snd]
    exact info_pair (h.independent.comp f g)
  apply get_injective
  change t • infoComp X (Prod.map f g) = (t • infoComp X f).prod (t • infoComp X g)
  rw [p, CenteredFamily.smul_prod]

theorem run_read (e : A ≃ B) (f : A → α) (t : ℝ≥0) :
    run e (read X f t) = read X (f ∘ e.symm) t := by
  apply get_injective
  rw [run_get]
  change (t • infoComp X f).comap _ _ = t • infoComp X (f ∘ e.symm)
  rw [comap_smul, infoComp_comap]

theorem dist_read_sq (f : A → α) (s t : ℝ≥0) :
    dist (read X f s) (read X f t) ^ 2 = ((s : ℝ) - t) ^ 2 * shannon f := by
  let := Fintype.ofFinite A
  rw [distance]
  change dist (s • infoComp X f) (t • infoComp X f) ^ 2 = _
  rw [dist_sq_eq, inner_smul_smul, inner_self, CatZeroCone.norm_smul,
    CatZeroCone.norm_smul, mul_pow, mul_pow, norm_infoComp_sq, shannon_eq_entropy]
  ring

theorem dist_read_of_refines {f : A → α} {g : A → β} (fg : Refines f g) (t : ℝ≥0) :
    dist (read X f t) (read X g t) ^ 2 = (t : ℝ) ^ 2 * (shannon f - shannon g) := by
  rw [distance]
  change dist (t • infoComp X f) (t • infoComp X g) ^ 2 = _
  rw [dist_smul_smul, mul_pow, across _ _ _ fg]

theorem anchor_prod (A B : Type) [Alphabet A] [Alphabet B] (t : ℝ≥0) :
    anchor X (A × B) t = anchor X A t ⊠ anchor X B t :=
  get_injective (prod_smul_one t).symm

theorem run_anchor (e : A ≃ B) (t : ℝ≥0) :
    run e (anchor X A t) = anchor X B t := by
  apply get_injective
  rw [run_get]
  change (t • (1 : CenteredFamily X A)).comap _ _ = t • (1 : CenteredFamily X B)
  rw [comap_smul, comap_one e.symm e.symm.bijective]

theorem dist_anchor_sq (A : Type) [Alphabet A] (s t : ℝ≥0) :
    dist (anchor X A s) (anchor X A t) ^ 2 = ((s : ℝ) - t) ^ 2 * Schanuel.width A := by
  rw [← read_id, ← read_id, dist_read_sq, shannon_id]

variable {X}

/-- Positive translations by the entire register are isometries. -/
def shift (x : State X A) (s : ℝ≥0) : State X A :=
  ⟨x.get ∔ s • (1 : CenteredFamily X A)⟩

theorem shift_dist (x y : State X A) (s : ℝ≥0) :
    dist (shift x s) (shift y s) = dist x y := by
  rw [distance, distance x]
  exact dist_add_smul_one x.get y.get s

theorem shift_pack (x : State X A) (y : State X B) (s : ℝ≥0) :
    shift (x ⊠ y) s = shift x s ⊠ shift y s := by
  apply get_injective
  change (x.get.prod y.get) ∔ s • 1 = (x.get ∔ s • 1).prod (y.get ∔ s • 1)
  rw [← prod_add_prod, prod_smul_one]

theorem shift_run (e : A ≃ B) (x : State X A) (s : ℝ≥0) :
    shift (run e x) s = run e (shift x s) := by
  apply get_injective
  rw [run_get]
  change x.get.comap _ _ ∔ s • 1 = (x.get ∔ s • 1).comap e.symm _
  rw [comap_add, comap_smul, comap_one e.symm e.symm.bijective]

theorem shift_norm (x : State X A) (s : ℝ≥0) :
    ‖(shift x s).get‖ ^ 2 = ‖x.get‖ ^ 2 + 2 * s * ⟪x.get, 1⟫ +
      (s : ℝ) ^ 2 * Schanuel.width A := by
  let := Fintype.ofFinite A
  change ‖x.get ∔ s • 1‖ ^ 2 = _
  rw [norm_coneAdd_sq, CatZeroCone.inner_smul_right, CatZeroCone.norm_smul, mul_pow,
    norm_one_sq, Schanuel.width, Nat.card_eq_fintype_card]
  ring

open NumberField IsDedekindDomain FiltrationCone

variable {L : Type} [Field L] [NumberField L] (Z : FiltrationCone L)
  (P : HeightOneSpectrum (𝓞 L)) {E : SampleSpace → A}

/-- The gate-compatible readings keep their full metric when evaluated
in the fixed-prime Rees space. Output maps need not be uniform. -/
theorem at_prime (u : Uniform E) (f : A → α) (g : A → β) (s t : ℝ≥0) :
    dist (read Z f s) (read Z g t) =
      dist (Rees.ray P (info Z (f ∘ E)) s) (Rees.ray P (info Z (g ∘ E)) t) := by
  rw [Rees.info_dist, distance]
  rw [← infoComp_apply _ u, ← infoComp_apply _ u, ← CenteredFamily.nnreal_smul_apply,
      ← CenteredFamily.nnreal_smul_apply, CenteredFamily.dist_apply]
  rfl

end
end V87.Families
