import V88.AscentRat

/-! The effective Kronecker theorem of the pinned AAC library in its
Euclidean normalization, applied to the single integral line. -/
namespace V88.UnitRow
open Finset Ascent
open scoped RealInnerProductSpace
noncomputable section

variable {X : Type}
def vec (x : X → ℤ) : EuclideanSpace ℝ X := .toLp 2 (Int.cast ∘ x)
def grid (u : X → ℤ) : AddSubgroup (EuclideanSpace ℝ X) :=
  (line u).comap (WithLp.addEquiv 2 _).toAddMonoidHom

variable [Fintype X]

theorem inner_value (x y : X → ℤ) : ⟪vec x,vec y⟫ = ((x ⬝ᵥ y : ℤ):ℝ) := by
  simp [PiLp.inner_apply,vec,dotProduct,mul_comm]

theorem integral_dual (u : X → ℤ) (c : EuclideanSpace ℝ X)
    (test : ∀ z ∈ grid u, integral ⟪c,z⟫) :
    ∃ h : X → ℤ, vec h = c ∧ h ⬝ᵥ u = 0 := by
  classical
  have coord (i : X) : integral (c i) := by
    have le := test (vec (Pi.single i 1)) (lattice u _)
    simpa [vec,PiLp.inner_apply,Pi.single_apply] using le
  choose h hh using (fun i => AddSubgroup.mem_zmultiples_iff.mp (coord i))
  have eq : vec h = c := PiLp.ext (fun i => by simpa [vec] using hh i)
  refine ⟨h,eq,vanish h u (fun v hv => ?_)⟩
  have yes := test (.toLp 2 v) hv
  rw [← eq] at yes
  simpa [vec,PiLp.inner_apply,integral,dotProduct,mul_comm] using yes

omit [Fintype X] in
theorem unit_coeff (u : X → ℤ) {v : EuclideanSpace ℝ X} (h : v ∈ grid u) :
    ∃ a : ℝ, ∃ z : X → ℤ, 0 ≤ a ∧ a < 1 ∧ v = a • vec u + vec z := by
  obtain ⟨a,z,hz⟩ : ∃ (a : ℝ) (z : X → ℤ), ∀ i, v i = a * u i + z i := h
  refine ⟨Int.fract a,fun i => z i + ⌊a⌋*u i,Int.fract_nonneg _,Int.fract_lt_one _,?_⟩
  ext i
  simp [hz,vec]
  rw [Int.fract]
  ring

theorem approx [Nonempty X] (u D : X → ℤ) {R t : ℝ} (pos : 0 < R)
    (test : ∀ h : X → ℤ, ‖vec h‖ ≤ R → h ⬝ᵥ u = 0 →
      integral (t * ((h ⬝ᵥ D : ℤ):ℝ))) :
    ∃ a : ℝ, ∃ z : X → ℤ, 0 ≤ a ∧ a < 1 ∧
      ‖t • vec D - (a • vec u + vec z)‖ ≤ (Fintype.card X : ℝ)^3/R := by
  let m := (Fintype.card X : ℝ)
  have pm : 0 < m := by unfold m; positivity
  obtain ⟨v,hv,near⟩ := (grid u).exists_norm_sub_le (div_pos pm pos) finrank_euclideanSpace
    (y := t • vec D) (by
      intro c short integer
      obtain ⟨h,rfl,kill⟩ := integral_dual u c integer
      rw [real_inner_smul_right,inner_value]
      apply test h _ kill
      have bound : m * ‖vec h‖ ≤ m * R := by
        rw [div_mul_eq_mul_div] at short
        exact (div_le_iff₀ pos).mp short
      exact (mul_le_mul_iff_right₀ pm).mp bound)
  obtain ⟨a,z,pa,ha,rfl⟩ := unit_coeff u hv
  exact ⟨a,z,pa,ha,near.trans_eq (by unfold m; ring)⟩

end
end V88.UnitRow
