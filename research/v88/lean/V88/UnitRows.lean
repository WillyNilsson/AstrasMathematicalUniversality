import V88.UnitReach

/-! Residue costs measured by the Euclidean norms of the rows. -/
namespace V88.UnitRow
open Finset
open scoped RealInnerProductSpace
noncomputable section

variable {X : Type}

theorem plus (h k : X → ℤ) : vec (h+k) = vec h + vec k := by
  ext i
  simp [vec]

theorem times (a : ℤ) (h : X → ℤ) : vec (a • h) = (a:ℝ) • vec h := by
  ext i
  simp [vec,zsmul_eq_mul]

theorem neg (h : X → ℤ) : vec (-h) = -vec h := by
  ext i
  simp [vec]

variable [Fintype X] (u D : X → ℤ) (R : ℝ)

def rows (n : ℕ) : Set ℤ := {z | ∃ h : X → ℤ, ‖vec h‖ ≤ n*R ∧
  h ⬝ᵥ u = 0 ∧ h ⬝ᵥ D = z}

theorem start : 0 ∈ rows u D R 0 := by
  refine ⟨0,?_,by simp,by simp⟩
  have t : vec (0 : X → ℤ) = 0 := by ext; simp [vec]
  simp [t]

theorem increasing (pr : 0 ≤ R) : Monotone (rows u D R) := by
  rintro i j h x ⟨z,l,v,e⟩
  exact ⟨z,l.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) pr),v,e⟩

theorem add (n : ℕ) (z x : ℤ) (hz : z ∈ rows u D R 1) (hx : x ∈ rows u D R n) :
    z+x ∈ rows u D R (n+1) := by
  obtain ⟨a,la,ea,rfl⟩ := hz
  obtain ⟨b,lb,eb,rfl⟩ := hx
  refine ⟨a+b,?_,by rw [add_dotProduct,ea,eb,add_zero],add_dotProduct ..⟩
  rw [plus]
  apply (norm_add_le ..).trans
  push_cast at la ⊢
  linarith

theorem minus (z : ℤ) (hz : z ∈ rows u D R 1) : -z ∈ rows u D R 1 := by
  obtain ⟨a,la,ea,rfl⟩ := hz
  refine ⟨-a,?_,?_,?_⟩
  · rw [neg,norm_neg]
    exact la
  · rw [neg_dotProduct,ea,neg_zero]
  · rw [neg_dotProduct]

theorem reading {n : ℕ} {z : ℤ} (hz : z ∈ rows u D R n) :
    |(z:ℝ)| ≤ n * (R*‖vec D‖) := by
  obtain ⟨a,la,_,rfl⟩ := hz
  rw [← inner_value, ← mul_assoc]
  exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right la (norm_nonneg _))

end
end V88.UnitRow
