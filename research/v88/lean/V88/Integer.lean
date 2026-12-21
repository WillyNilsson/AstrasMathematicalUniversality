import V88.Lift

/-!
For the ordinary integral lattice, dual tests are just integer vectors.
We record the complete quantitative assertion with a general family of allowed
exceptional sets. The local detectors are allowed to use the weaker (Euclidean)
cutoff rather than testing an entire box.
-/

open Finset Submodule
open scoped RealInnerProductSpace
open Fintype (card)

noncomputable section

namespace V88.Block

section
variable {X : Type} [Fintype X]

/-- View an integer array as a vector in real Euclidean space. -/
def Z (X : Type) [Fintype X] : (X → ℤ) →+ EuclideanSpace ℝ X :=
  (WithLp.addEquiv 2 (X → ℝ)).symm.toAddMonoidHom.comp ((Int.castAddHom ℝ).compLeft X)

@[simp] theorem coordinate (v : X → ℤ) (i : X) : Z X v i = (v i : ℝ) := rfl

theorem pair (v w : X → ℤ) : ⟪Z X v, Z X w⟫ = ((w ⬝ᵥ v : ℤ) : ℝ) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]

theorem single [DecidableEq X] (i : X) : Z X (Pi.single i 1) = EuclideanSpace.single i 1 := by
  ext j
  by_cases h : j = i <;> simp [h]

theorem self_dual (c : EuclideanSpace ℝ X)
    (test : ∀ h, ⟪c, Z X h⟫ ∈ AddSubgroup.zmultiples (1 : ℝ)) :
    ∃ z, Z X z = c := by
  classical
  have int (i : X) : ∃ k : ℤ, (k : ℝ) = c i := by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (test (Pi.single i 1))
    rw [single, EuclideanSpace.inner_single_right] at hk
    exact ⟨k, by simpa using hk⟩
  choose z hz using int
  exact ⟨z, PiLp.ext hz⟩

/-- Only integral vectors of the given Euclidean length have to be tested. -/
theorem dual_test {q : ℝ} {x : X → ℤ} {R : Set (X → ℤ)}
    (h : ∀ z, ‖Z X z‖ ≤ q → (∀ v ∈ R, z ⬝ᵥ v = 0) → z ⬝ᵥ x = 0) :
    Detect (Z X) (Z X '' R) q x := by
  intro c hc hlat orth
  obtain ⟨z, rfl⟩ := self_dual c hlat
  rw [pair, dotProduct_comm]
  norm_cast
  refine h z hc ?_
  intro v hv
  have zero := orth _ ⟨v, hv, rfl⟩
  rw [pair] at zero
  exact_mod_cast zero

end
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

/-- Blockwise detection on integral vectors implies detection of the product.
The test needs exceptional vectors only from a spanning list, even if they generate
a proper sublattice. -/
theorem integer (Ψ : ContinuousMultilinearMap ℝ (fun i => EuclideanSpace ℝ (X i)) ℝ)
    (A R : ∀ i, Set (X i → ℤ)) (B q : ι → ℝ) (H : Set (Finset ι))
    (spans : ∀ i, span ℝ (Z (X i) '' A i) = ⊤)
    (pos : ∀ i, 0 < q i)
    (integral : ∀ v : ∀ i, X i → ℤ, ∃ z : ℤ, Ψ (fun i => Z (X i) (v i)) = (z : ℝ))
    (bound : ∀ i, ∀ b ∈ R i, ‖Z (X i) b‖ ≤ B i)
    (kill : ∀ s ∈ H, ∀ v : ∀ i, X i → ℤ, (∀ i, v i ∈ choices A R s i) → Ψ (fun i => Z (X i) (v i)) = 0)
    {x : ∀ i, X i → ℤ}
    (detect : ∀ i z, ‖Z (X i) z‖ ≤ q i → (∀ v ∈ R i, z ⬝ᵥ v = 0) → z ⬝ᵥ x i = 0)
    (gap : ∀ t : Finset ι, t ∉ H → ‖Ψ‖ * ∏ i,
      t.piecewise (fun j => 3 * ((card (X j) : ℝ) ^ 3 / q j)) B i < 1) :
    Ψ (fun i => Z (X i) (x i)) = 0 := by
  classical
  by_contra hne
  have int (v : ∀ i, EuclideanSpace ℝ (X i)) (hv : ∀ i, v i ∈ Set.range (Z (X i))) :
      ∃ z : ℤ, Ψ v = (z : ℝ) := by
    choose w hw using hv
    simpa [show (fun i => Z (X i) (w i)) = v from funext hw] using integral w
  have zero (s) (hs : s ∈ H) (v : ∀ i, EuclideanSpace ℝ (X i))
      (hv : ∀ i ∉ s, v i ∈ Z (X i) '' R i) : Ψ v = 0 := by
    by_contra h
    obtain ⟨u, hu, ne⟩ := witness Ψ.toMultilinearMap
      (fun i => Z (X i) '' choices A R s i) (x := v) (by
        intro i
        by_cases hi : i ∈ s
        · simp [choices, hi, spans]
        · simpa [choices, hi] using (subset_span (R := ℝ) (hv i hi))) h
    choose w hw eq using hu
    exact ne (by change Ψ u = 0; rw [← show (fun i => Z (X i) (w i)) = u from funext eq]
                 exact kill s hs w hw)
  have bd (i) (b) (h : b ∈ Z (X i) '' R i) : ‖b‖ ≤ B i := by
    obtain ⟨a, ha, rfl⟩ := h
    exact bound i a ha
  obtain ⟨s, hs, big⟩ := obstruction (fun i => Z (X i)) (fun i => Z (X i) '' R i)
    Ψ (fun i => card (X i)) B q H (by intro i; simp) (fun i => by positivity) pos
    int (fun _ => Set.image_subset_range _ _) bd zero (fun i => dual_test (detect i)) hne
  exact big.not_gt (gap s hs)

end V88.Block
