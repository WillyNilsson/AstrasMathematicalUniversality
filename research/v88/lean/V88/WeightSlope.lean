import V88.WeightLimit

/-! Two tangents at each fixed radius, without assuming
that the leaf losses remain bounded as the radius grows. -/
namespace V88.Stable.Tree
noncomputable section

variable {ι : Type*}

def shift (f d : ι → ℝ) (r : ℝ) := fun i => f i - d i/r
def dropAt (f d : ι → ℝ) (r : ℝ) (t : Tree ι) :=
  r * (val f t - val (shift f d r) t)

theorem upper (f d : ι → ℝ) {r : ℝ} (pos : 0 < r) (t : Tree ι) :
    dropAt f d r t ≤ charge f d t := by
  have l := loss (f := f) (p := shift f d r)
    (d := fun i => f i - shift f d r i) (fun _ => le_rfl) t
  refine (mul_le_mul_of_nonneg_left l pos.le).trans_eq ?_
  rw [← scale]
  simp only [shift,sub_sub_cancel,mul_div_cancel₀ _ pos.ne']

theorem lower (f d : ι → ℝ) {r : ℝ} (pos : 0 < r) (t : Tree ι) :
    charge (shift f d r) d t ≤ dropAt f d r t := by
  have h := loss (f := shift f d r) (p := f)
    (d := fun i => shift f d r i - f i) (fun _ => le_rfl) t
  have z := mul_le_mul_of_nonneg_left h pos.le
  have e : (fun i => r*(shift f d r i-f i)) = fun i => (-1:ℝ)*d i := by
    funext i
    unfold shift
    rw [sub_right_comm,sub_self,zero_sub,mul_neg,mul_div_cancel₀ _ pos.ne',neg_one_mul]
  rw [← scale,e,scale] at z
  unfold dropAt
  linarith

theorem drop_mono (f : ι → ℝ) {a b : ι → ℝ} (le : ∀ i, a i ≤ b i)
    {r : ℝ} (pr : 0 < r) (t : Tree ι) :
    dropAt f a r t ≤ dropAt f b r t :=
  mul_le_mul_of_nonneg_left (sub_le_sub_left (val_mono
    (fun i => sub_le_sub_left (div_le_div_of_nonneg_right (le i) pr.le) (f i)) t) _) pr.le

end
end V88.Stable.Tree
