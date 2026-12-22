import V88.QuadWindow

/-! The final conversion from a family of grids to the uniform
failure of bounded integral readings. The hypotheses spell out the
geometric and arithmetic estimates needed from a grid. -/
namespace V88.GridPrice
open Real NumberField Ascent
open scoped NumberField.House
noncomputable section

variable {X L : Type} [Fintype X] [Field L] [NumberField L]

def supply (D : X → 𝓞 L) (F : (X → 𝓞 L) → ℝ)
    (u H x W s τ δ t : ℝ) : Prop :=
  ∀ k j : ℕ, 1 ≤ j → t ≤ size k j u → size k j u ≤ 2*t →
    x*j*u+104*log (j+1:ℝ) ≤ W*s*j →
    ∃ (T : X → 𝓞 L) (J : Ideal (𝓞 L)) (G : X → 𝓞 L) (E : X → L) (c : L),
      T ≠ 0 ∧ F T ≤ (4-δ)*size k j u ∧
      (∀ i, ‖T i‖ ≤ exp (H*cells k j)) ∧ c ≠ 0 ∧
      (∀ i, (T i:L) = c*((D i:L)-G i-E i)) ∧
      (∀ z ∈ J, z ≠ 0 → exp (τ*cells k j) ≤ ‖z‖) ∧
      (∀ i, G i ∈ J) ∧ (∀ i, house (E i) ≤ exp (2*t-τ*cells k j))

theorem invisible {u H x W s τ δ : ℝ} (pu : 0 < u) (ph : 0 < H) (ps : 0 < τ)
    (stress : x*u < W*s) (discount : 0 < δ) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ t A : ℝ, 0 < t → C*t ≤ A → A ≤ t^2 →
      ∀ (X L : Type) [Fintype X] [Field L] [NumberField L],
      ∀ (D : X → 𝓞 L) (F : (X → 𝓞 L) → ℝ),
      (Fintype.card X:ℝ) ≤ exp (4*t) → (∀ i, ‖D i‖ ≤ 1) →
      supply D F u H x W s τ δ t →
      ∃ T : X → 𝓞 L, T ≠ 0 ∧ F T ≤ (4-δ/2)*t ∧
        (∀ i, ‖T i‖ ≤ exp A) ∧ sees (exp (η*A)) T D := by
  obtain ⟨α,C,pa,pc,e⟩ := window pu ph ps stress discount
  refine ⟨τ*α/3,C,by positivity,pc,?_⟩
  intro t A pt lo hi X L _ _ _ D F card good source
  obtain ⟨k,j,pj,lt,gt,b,disc,height,num,wide⟩ := e t A pt lo hi
  obtain ⟨T,J,G,E,c,ne,price,hh,nz,eq,gap,high,low⟩ := source k j pj lt gt b
  exact ⟨T,ne,price.trans disc,fun i => (hh i).trans (exp_le_exp.mpr height),
    detect pt ps pa wide num card gap nz eq good high low⟩

end
end V88.GridPrice
