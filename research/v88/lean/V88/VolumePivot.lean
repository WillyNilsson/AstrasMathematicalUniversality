import V88.ExactSign

/-! Elementary row projections for the determinant estimate. -/
namespace V88.Volume
open Finset Matrix ExactSupport
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

def project (A : Matrix X X ℝ) (s : Finset X) (i : X) :=
  Matrix.of fun j => if j ∈ s then away (A i) (A j) else A j

theorem proj_row (A : Matrix X X ℝ) (s : Finset X) (i j : X) :
    project A s i j = if j ∈ s then away (A i) (A j) else A j := rfl

theorem proj_det (A : Matrix X X ℝ) (s : Finset X) (i : X) (hi : i ∉ s) :
    (project A s i).det = A.det := by
  induction s using Finset.induction_on with
  | empty => have h : project A ∅ i = A := by ext j k; simp [project]
             rw [h]
  | @insert j s hj ih =>
    simp only [Finset.mem_insert,not_or] at hi
    obtain ⟨hne,hn⟩ := hi
    let B := project A s i
    let c := -(dot (A j) (A i)/dot (A i) (A i))
    have hh : project A (insert j s) i = B.updateRow j (B j + c • B i) := by
      ext k l
      rw [Matrix.updateRow_apply]
      by_cases hk : k = j
      · subst k
        simp [B,proj_row,hj,hn,c,away,sub_eq_add_neg]
      · simp [proj_row,hk,B]
    rw [hh,Matrix.det_updateRow_add_smul_self B (Ne.symm hne)]
    exact ih hn

omit [DecidableEq X] in
theorem dot_same (u v : X → ℝ) : dot (away u v) u = 0 := by
  rw [dot_left]
  by_cases h : dot u u = 0
  · have hz (x : X) : u x = 0 := by
      have hh := Finset.single_le_sum (f := fun i => u i ^ 2)
        (fun i _ => sq_nonneg _) (mem_univ x)
      rw [← dot_self,h] at hh
      nlinarith
    simp [dot,hz]
  · rw [div_mul_cancel₀ _ h,sub_self]

theorem proj_norm (A : Matrix X X ℝ) (s : Finset X) (i j : X) :
    dot (project A s i j) (project A s i j) ≤ dot (A j) (A j) := by
  rw [proj_row]
  split
  · rw [dot_self,dot_self]
    exact shorter _ _
  · exact le_rfl

end
end V88.Volume
