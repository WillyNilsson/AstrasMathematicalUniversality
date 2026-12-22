import Lib.GeometryOfNumbers.Transference

/-! A single high-dimensional integral line in a torus. Real coefficients
are taken modulo 1 before making them rational. The error radius does
not involve the height of the generator. We invoke the pinned AAC
effective Kronecker theorem on this group. -/
namespace V88.Ascent
open Finset
noncomputable section

variable {X : Type}
def line (u : X → ℤ) : AddSubgroup (X → ℝ) where
  carrier := {v | ∃ (a : ℝ) (z : X → ℤ), ∀ i, v i = a * u i + z i}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro v w ⟨a,y,h⟩ ⟨b,z,k⟩
    exact ⟨a+b,y+z,fun i => by simp [h,k]; ring⟩
  neg_mem' := by
    rintro v ⟨a,y,h⟩
    exact ⟨-a,-y,fun i => by simp [h,add_comm]⟩

theorem lattice (u z : X → ℤ) : Int.cast ∘ z ∈ line u :=
  ⟨0,z,fun _ => by simp⟩

variable [Fintype X]

theorem vanish (h u : X → ℤ)
    (test : ∀ v ∈ line u, (Int.cast ∘ h) ⬝ᵥ v ∈ AddSubgroup.zmultiples (1:ℝ)) :
    h ⬝ᵥ u = 0 := by
  by_contra bad
  let c := (2 * ((h ⬝ᵥ u : ℤ) : ℝ))⁻¹
  have t := test (fun i => c * u i) ⟨c,0,fun _ => by simp⟩
  have eq : (Int.cast ∘ h) ⬝ᵥ (fun i => c * u i) = (2:ℝ)⁻¹ := by
    calc _ = c * ((h ⬝ᵥ u : ℤ) : ℝ) := by
                simp [dotProduct,mul_sum, mul_left_comm]
         _ = _ := by
                have hn : ((h ⬝ᵥ u : ℤ) : ℝ) ≠ 0 := by exact_mod_cast bad
                unfold c
                field_simp
  exact Real.inv_two_notMem_zmultiples_one (eq ▸ t)

def integral (x : ℝ) := x ∈ AddSubgroup.zmultiples (1:ℝ)

theorem close_real (u D : X → ℤ) {R t : ℝ} (pos : 0 < R)
    (test : ∀ h : X → ℤ, (∀ i, |(h i : ℝ)| ≤ R) → h ⬝ᵥ u = 0 →
      integral (t * ((h ⬝ᵥ D : ℤ) : ℝ))) :
    ∃ (b : ℝ) (z : X → ℤ), 0 ≤ b ∧ b < 1 ∧
      ∀ i, |t*D i - (b*u i+z i)| ≤ (Fintype.card X : ℝ)^3/R := by
  obtain ⟨v,hv,near⟩ := AddSubgroup.exists_norm_sub_le_of_intCast_mem
    (lattice u) pos (y := fun i => t * D i) (by
      intro h le int
      have l := test h le (vanish h u int)
      simpa [integral,dotProduct,mul_sum,mul_left_comm] using l)
  obtain ⟨a,z,h⟩ := hv
  refine ⟨Int.fract a,fun i => z i + ⌊a⌋*u i,Int.fract_nonneg _,Int.fract_lt_one _,fun i => ?_⟩
  have f : Int.fract a * (u i:ℝ) + ((z i + ⌊a⌋*u i:ℤ):ℝ) = v i := by
    rw [h,Int.fract]
    push_cast
    ring
  rw [f]
  exact (norm_le_pi_norm ((fun i => t * D i)-v) i).trans near

end
end V88.Ascent
