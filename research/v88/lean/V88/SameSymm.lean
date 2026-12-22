import V88.SameExpand

/-! The selected coefficient is evaluation of one symmetrized
integer form on the ordered product. -/
namespace V88.Repeat
open Finset Ascent
noncomputable section

variable {X : Type} [Fintype X] {n : ℕ}

def symm (h : (Fin n → X) → ℤ) (v : Fin n → X) :=
  ∑ a ∈ choices n, h (v ∘ a)

theorem rearrange (h : (Fin n → X) → ℤ) (U : Fin n → X → ℤ)
    (a : Choice n) (ha : a ∈ choices n) :
    ∑ v, h (v ∘ a) * tensor U v = h ⬝ᵥ tensor (U ∘ a) := by
  let e := Equiv.ofBijective a (bijective ha)
  let c : (Fin n → X) ≃ (Fin n → X) :=
    ⟨fun v => v ∘ a,fun v => v ∘ e.symm,
      fun v => funext fun i => congrArg v (e.apply_symm_apply i),
      fun v => funext fun i => congrArg v (e.symm_apply_apply i)⟩
  apply Fintype.sum_equiv c
  intro v
  change h (v ∘ a) * (∏ i, U i (v i)) = h (v ∘ a) * (∏ i, U (a i) (v (a i)))
  exact congrArg (h (v ∘ a) * ·) (e.prod_comp (fun i => U i (v i))).symm

theorem read (h : (Fin n → X) → ℤ) (U : Fin n → X → ℤ) :
    symm h ⬝ᵥ tensor U = ∑ a ∈ choices n, h ⬝ᵥ tensor (U ∘ a) := by
  change ∑ v, symm h v * tensor U v = _
  simp only [symm,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a ha => rearrange h U a ha

theorem diagonal (h : (Fin n → X) → ℤ) (D : X → ℤ)
    (kill : symm h ⬝ᵥ pure n D = 0) : h ⬝ᵥ pure n D = 0 := by
  unfold pure at kill
  rw [read] at kill
  have one : 0 < #(choices n) := card_pos.mpr ⟨id,identity n⟩
  change ∑ _ ∈ choices n, h ⬝ᵥ pure n D = 0 at kill
  rw [sum_const,nsmul_eq_mul] at kill
  exact (mul_eq_zero.mp kill).resolve_left (by positivity)

theorem criterion {b : ℤ} (pos : 0 < b) (U : Fin n → X → ℤ)
    (D : X → ℤ) (h : (Fin n → X) → ℤ)
    (small : ∑ a : Choice n, |h ⬝ᵥ tensor (U ∘ a)| < b)
    (test : symm h ⬝ᵥ tensor U = 0 → symm h ⬝ᵥ pure n D = 0)
    (kill : h ⬝ᵥ pure n (pack b U) = 0) :
    h ⬝ᵥ pure n D = 0 :=
  diagonal h D (test ((read h U).trans (distinct pos U h small kill)))

end
end V88.Repeat
