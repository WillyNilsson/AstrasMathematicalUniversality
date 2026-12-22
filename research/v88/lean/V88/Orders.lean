import V88.Format

/-!
Direct sums on any finite set of slots. Use the rearrangement theorem from
New.Seed.Tensor.Sums and the method of types of Gaussian.Layout.Sums, here
for an arbitrary functional without plane geometry.
-/

open Tensor TensorClass Partitions Real Finset Discrete MulAction
open Fintype (card)
open scoped Classical

noncomputable section

namespace V88.Direct

variable {V X S I A : Type} [ValuedSeminormedRing A] [Fintype X] [Fintype I]
    [Fintype V] [Nonempty V] (F : Functional A S) (y : V → S)
    (κ : Partitions V X) (T : I → X → A)

def tagged (s : X × I) : A := T s.2 s.1

def block {n : ℕ} (a : Set (Fin n → I)) (s : Fin n → X × I) : A :=
  if rearrangements (Prod.snd ∘ s) = a then ∏ i, tagged T (s i) else 0

def tagSize : ℝ := F.comap y (classOf (κ.prod ⊥) (tagged T))

def chunk {n : ℕ} (a : Set (Fin n → I)) : ℝ :=
  F.comap y (classOf (Partitions.pi fun _ : Fin n => κ.prod ⊥) (block T a))

theorem below {n : ℕ} (w : Fin n → I) :
    chunk F y κ T (rearrangements w) ≤ tagSize F y κ T ^ n := by
  unfold chunk tagSize
  rw [← Functional.apply_nsmul, ← classOf_pow]
  apply (F.comap y).isAsympMonotone.monotone
  apply IsSimulatedBy.classOf_le
  let v : V := Classical.arbitrary V
  apply IsSimulatedBy.ite (v := v)
  intro x z same
  have eq : Prod.snd ∘ x = Prod.snd ∘ z := funext fun i => (same i).2
  exact congrArg (fun u => rearrangements u = rearrangements w) eq

theorem upper (b : ℝ) (hb : 0 ≤ b) (h : ∀ n (w : Fin n → I),
    chunk F y κ T (rearrangements w) ≤ b^n) : tagSize F y κ T ≤ b := by
  refine le_of_forall_pow_le_pow_mul_exp (c := 0)
    (d := F.ghzRate y * card I) hb fun n _ => ?_
  let types := univ.image (rearrangements : (Fin n → I) → _)
  have few : log #types ≤ card I * log (n+1) := by
    simpa using log_natCast_le_log_natCast
      (show #types ≤ (n+1)^card I from card_image_le_of_smul orbit_smul)
  have split : (fun s : Fin n → X × I => ∏ i, tagged T (s i)) = ∑ a ∈ types, block T a := by
    funext s
    simp [block, types]
  have bounded : ∀ a ∈ types, chunk F y κ T a ≤ b^n := by
    intro a ha
    obtain ⟨w,_,rfl⟩ := mem_image.1 ha
    exact h n w
  unfold tagSize
  rw [← Functional.apply_nsmul, ← classOf_pow, split]
  refine (F.apply_sum_le y types (μ := block T) (pow_nonneg hb n) bounded).trans ?_
  rw [zero_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2
    (mul_le_mul_of_nonneg_left few (F.ghzRate_nonneg _))) (pow_nonneg hb n)

theorem chunk_eq {n : ℕ} (w : Fin n → I) :
    chunk F y κ T (rearrangements w) =
      exp (F.ghzRate y * log (card (rearrangements w))) *
        ∏ i, F.comap y (classOf κ (T (w i))) := by
  rw [mul_comm, ← F.comap_ghz, ← Functional.apply_sum, ← Functional.apply_add,
      ← classOf_pi, ghz, ← classOf_prod, kron_one]
  obtain ⟨h,k⟩ := isSimulatedBy_pow_ite_rearrangements (κ := κ) (μ := T) w
  exact ((F.comap y).isAsympMonotone.monotone k.classOf_le).antisymm
    ((F.comap y).isAsympMonotone.monotone h.classOf_le)

end V88.Direct
