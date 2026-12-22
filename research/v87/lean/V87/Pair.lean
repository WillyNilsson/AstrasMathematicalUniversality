import V87.Diagonal

/-!
For any two retained rows of a centered view, its full cost is
exactly that of a shared bit on the sites that distinguish the rows.
The coefficients may be unequal or zero.
-/

open Function Finset Real Discrete ModP NumberField IsDedekindDomain
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped NNReal Classical

noncomputable section

namespace V87.Pair

variable {S X : Type}

def active (V : View S X) (x : Bool → X) : Finset S :=
  V.finite_supp.toFinset.filter fun t => ¬V.rel t (x false) (x true)

@[simp] theorem mem_active (V : View S X) (x : Bool → X) (t : S) :
    t ∈ active V x ↔ ¬V.rel t (x false) (x true) := by
  rw [active, mem_filter, Set.Finite.mem_toFinset]
  exact ⟨And.right, fun h => ⟨⟨_, _, h⟩, h⟩⟩

theorem reduce (V : View S X) (x : Bool → X) :
    V.comap x = View.copies (active V x) id := by
  ext t a b
  simp only [View.rel_comap, View.rel_copies, mem_active, id_eq]
  cases a <;> cases b
  · simp
  · simp
  · have eq : V.rel t (x true) (x false) ↔ V.rel t (x false) (x true) :=
      ⟨V.symm, V.symm⟩
    simp [eq]
  · simp

variable {K : Type} [Zero S] [DecidableEq S] [Field K]
  {w : Finset S → ℝ} {v : AbsoluteValue K ℝ} (p : Price w v) (V : View S X) (x : Bool → X)

theorem weighted (a : Bool → K) :
    p.cost (V.comap x).center a =
    soft (w (insert 0 (active V x))) (fun b => logBot (v (a b))) := by
  have eq : (V.comap x).center =
      View.copies (insert 0 (active V x)) (id : Bool → Bool) := by
    rw [reduce]
    ext
    simp only [View.rel_center, View.rel_copies, id_eq, mem_insert, or_imp]
    exact and_comm
  rw [eq]
  exact Diagonal.weighted p _ a (insert_nonempty ..)

theorem value :
    p.center (V.comap x) = w (insert 0 (active V x)) * log 2 := by
  rw [reduce, p.center_copies]
  simp [Nat.card_eq_fintype_card]

open CatZeroCone in
theorem arithmetic {L : Type} [Field L] [NumberField L] (X₀ : FiltrationCone L)
    (Q : HeightOneSpectrum (𝓞 L)) {E : SampleSpace → Bool} (u : Uniform E) :
    p.center (V.comap x) = w (insert 0 (active V x)) *
      Q.pairing.pair (info X₀ E) (info X₀ E) := by
  rw [value, pairing_info_eq, inner_self, norm_info_sq u.dependsOnFinite]
  have h := u.entropy_comp (id : Bool → Bool)
  simp only [id_comp] at h
  rw [h, ← Fibres.finite_entropy, Law.H_eq_avg]
  have ma : (Law.uniform Bool).map id = Law.uniform Bool := Law.map_id _
  simp [ma]

end V87.Pair
