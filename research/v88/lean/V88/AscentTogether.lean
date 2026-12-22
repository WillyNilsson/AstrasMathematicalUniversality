import V88.AscentPrices
import V88.AscentBase

/-! Staging, the common price loss, transfer and the rational
half-target approximation for finite families of number-field arrays. -/
namespace V88.Ascent
open Finset NumberField Trace Filter
open scoped NumberField.House
noncomputable section

variable {X : ℕ → Type} [∀ n, Fintype (X n)] {I : Type} [Group I] [Fintype I]
  [DecidableEq I] (L : Type) [Field L] [NumberField L]

def target (I : Type) [Fintype I] (D : ∀ n, X n → ℤ) (n : ℕ) :=
  tensor (fun _ : I => D n)

theorem together (D : ∀ n, X n → ℤ) (p : ∀ n, I → (X n → 𝓞 L) → ℝ)
    (w δ : ℕ → ℝ) {B Q : ℝ} (q : 1 ≤ Q) (b : 1 ≤ B)
    (size : ∀ n, (Fintype.card (X n) : ℝ) ≤ Q^n) (small : ∀ n x, ‖(D n x:𝓞 L)‖ ≤ 1)
    (can : available (fun n x => (D n x:𝓞 L)) (fun i n u =>
      (∀ j, p n j u ≤ w n) ∧ p n i⁻¹ u ≤ w n - δ n))
    (e : Fin (Fintype.card (Trace.I L)) ≃ Trace.I L) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n in atTop, ∃ f : I → X n → 𝓞 L,
      (∀ i x, ‖f i x‖ ≤ M^n) ∧
      (∀ j, ∑ i, p n j (f i) ≤ (Fintype.card I : ℝ) * w n - δ n) ∧
      ∀ ε : ℝ, (Fintype.card (I → X n) : ℝ)^3/B^n < ε →
      ∀ a : ℤ, 0 < a → (∀ h : (I → X n) → ℤ, (∀ x, |(h x:ℝ)| ≤ B^n) →
        ∀ i, |h ⬝ᵥ integralTrace L (tensor f) i| < a) →
      ∃ (c : ℚ) (z : (I → X n) → ℤ), 0 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 1 ∧
        ∀ x, |(target I D n x:ℝ)/2 -
          ((c:ℝ)*store a (integralTrace L (tensor f) ∘ e) x+z x)| < ε := by
  obtain ⟨M,hm,sys⟩ := simultaneous (fun n x => (D n x:𝓞 L)) p w δ q b size small can
  refine ⟨M,hm,?_⟩
  filter_upwards [sys] with n nh
  obtain ⟨f,hf,seen,prices⟩ := nh
  refine ⟨f,hf,prices,fun ε gap a pos fits =>
    transfer L pos (tensor f) (target I D n) (pow_pos (by linarith) n) gap e fits ?_⟩
  have eq : (fun x => (target I D n x:𝓞 L)) =
      tensor (fun _ : I => fun x => (D n x:𝓞 L)) := by
    funext x
    simp [target,tensor]
  rw [eq]
  exact seen

end
end V88.Ascent
