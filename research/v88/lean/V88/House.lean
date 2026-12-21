import V88.Trace

/-! Quantitative preservation and reflection of global AAC tests. -/

open Finset NumberField Tensor TensorClass Real
open scoped NumberField.House Pointwise

noncomputable section

namespace V88.Trace

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

abbrev inc := algebraMap (𝓞 K) (𝓞 L)

omit [NumberField K] in
theorem row_budget :
    ∃ C : NNReal, ∀ i : I L, Module.finrank K L * ‖RingOfIntegers.basis L i‖ ≤ exp (C : ℝ) := by
  let a := fun i : I L => (Module.finrank K L : ℝ) * ‖RingOfIntegers.basis L i‖
  have pos (i) : 0 ≤ a i := by unfold a; positivity
  let total := ∑ i, a i
  have nonneg : 0 ≤ total := sum_nonneg fun i _ => pos i
  refine ⟨⟨total, nonneg⟩, fun i => ?_⟩
  have le : a i ≤ total := single_le_sum (fun j _ => pos j) (mem_univ i)
  exact (le.trans (le_add_of_nonneg_right zero_le_one)).trans (add_one_le_exp _)

variable {X J V : Type} [Fintype X]

theorem budget {C : NNReal} {u : 𝓞 L} (h : Module.finrank K L * ‖u‖ ≤ exp (C : ℝ))
    {φ : X → 𝓞 L} {c : NNReal} (bd : mass φ ≤ exp (c : ℝ)) :
    mass (row K L u ∘ φ) ≤ exp ((C+c : NNReal) : ℝ) := by
  rw [NNReal.coe_add, exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bd (exp_nonneg _))
  rw [mass, mass, mul_sum]
  exact sum_le_sum fun i _ => (row_norm K L u (φ i)).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- If a large-field row detects the target, some integral trace detects it
as well. The additive cost C is uniform over all dimensions. -/
theorem descend_row {C : NNReal}
    (hC : ∀ i : I L, Module.finrank K L * ‖RingOfIntegers.basis L i‖ ≤ exp (C : ℝ))
    {φ : X → 𝓞 L} {c : NNReal} (bd : mass φ ≤ exp (c : ℝ))
    (S : X → 𝓞 K) (ne : φ ⬝ᵥ inc K L ∘ S ≠ 0) :
    ∃ ψ : X → 𝓞 K, mass ψ ≤ exp ((C+c : NNReal) : ℝ) ∧ ψ ⬝ᵥ S ≠ 0 ∧
      ∀ R : X → 𝓞 K, φ ⬝ᵥ inc K L ∘ R = 0 → ψ ⬝ᵥ R = 0 := by
  obtain ⟨i, hi⟩ := separates K L _ ne
  let u := RingOfIntegers.basis L i
  refine ⟨row K L u ∘ φ, budget K L (hC i) bd, ?_, ?_⟩
  · rw [← row_dot]
    exact hi
  · intro R hz
    rw [← row_dot, hz]
    apply RingOfIntegers.coe_injective
    rw [row_cast]
    simp


theorem reflect {δ e : ℝ} (p : TensorClass (𝓞 K) V × ℝ)
    (D : Set (TensorClass (𝓞 K) V × ℝ))
    (h : ImagesInHull δ e (Change.up (inc K L) p) (Change.up (inc K L) '' D)) :
    ImagesInHull δ e p D := by
  intro W X _ g τ S hS
  obtain ⟨J, _, _, E, few, mem, image, test⟩ :=
    h g τ (inc K L ∘ S) ((images_push_map g).ge ⟨S, hS, rfl⟩)
  choose q member extension using mem
  obtain rfl := funext extension
  choose R hr hr' using fun j => (images_push_map g).le (image j)
  refine ⟨J, _, q, R, few, member, hr, ?_⟩
  intro φ c bd
  have short : mass (inc K L ∘ φ) ≤ exp (c : ℝ) :=
    le_trans (sum_le_sum fun i _ => map_norm K L (φ i)) bd
  refine forall_abv_lt_exp_iff.mpr ?_
  intro van
  have hzero := forall_abv_lt_exp_iff.mp (test (inc K L ∘ φ) c short) (by
    intro j cheap
    rw [← hr' j, ← RingHom.map_dotProduct, van j cheap, map_zero])
  rw [← RingHom.map_dotProduct] at hzero
  exact map_injective K L (hzero.trans (map_zero _).symm)

theorem preserve {δ e : ℝ} (pos : 0 ≤ δ) {C : NNReal}
    (hC : ∀ i : I L, Module.finrank K L * ‖RingOfIntegers.basis L i‖ ≤ exp (C : ℝ))
    (p : TensorClass (𝓞 K) V × ℝ) (D : Set (TensorClass (𝓞 K) V × ℝ))
    (h : ImagesInHull δ e p D) :
    ImagesInHull δ (e + δ*C) (Change.up (inc K L) p) (Change.up (inc K L) '' D) := by
  intro W X _ g τ S hS
  obtain ⟨T, ht, rfl⟩ := (images_push_map g).le hS
  obtain ⟨J, _, q, R, few, member, image, test⟩ := h g τ T ht
  have le : e ≤ e + δ*C := le_add_of_nonneg_right (mul_nonneg pos (NNReal.coe_nonneg C))
  refine ⟨J, _, fun j => Change.up (inc K L) (q j), fun j => inc K L ∘ R j,
    few.trans (exp_le_exp.mpr le), fun j => ⟨_, member j, rfl⟩,
    fun j => (images_push_map g).ge ⟨R j, image j, rfl⟩, ?_⟩
  intro φ c bd
  refine forall_abv_lt_exp_iff.mpr ?_
  intro van
  by_contra ne
  obtain ⟨ψ, small, detect, kills⟩ := descend_row K L hC bd T ne
  refine detect (forall_abv_lt_exp_iff.mp (test ψ (C+c) small) ?_)
  intro j hj
  apply kills (R j)
  apply van j
  change (q j).2 ≤ p.2 + (e + δ * C) + δ * c
  rw [NNReal.coe_add] at hj
  linarith
