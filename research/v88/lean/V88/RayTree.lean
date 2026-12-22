import V88.RayJoin

/-! No bound on the number of additions is used.
The size at a branch is an average computed from global prices. -/
namespace V88.Stable

inductive Tree (ι : Type*)
  | atom (i : ι)
  | tensor (t u : Tree ι)
  | blocks (w : ℝ) (t u : Tree ι)

namespace Tree
noncomputable section
variable {ι : Type*}

def val (f : ι → ℝ) : Tree ι → ℝ
  | atom i => f i
  | tensor t u => val f t + val f u
  | blocks w t u => join w (val f t) (val f u)

def charge (f d : ι → ℝ) : Tree ι → ℝ
  | atom i => d i
  | tensor t u => charge f d t + charge f d u
  | blocks w t u => blend (share w (val f t) (val f u)) (charge f d t) (charge f d u)

def size (f : ι → ℝ) := charge f (fun _ => 1)

theorem loss {f p d : ι → ℝ} (low : ∀ i, f i - p i ≤ d i) (t : Tree ι) :
    val f t - val p t ≤ charge f d t := by
  induction t with
  | atom i => exact low i
  | tensor t u l r =>
    simp only [val,charge]
    linarith
  | blocks w t u l r =>
    exact (tangent ..).trans (blend_mono (unit ..) l r)

theorem mono (f : ι → ℝ) {a b : ι → ℝ} (le : ∀ i, a i ≤ b i) (t : Tree ι) :
    charge f a t ≤ charge f b t := by
  induction t with
  | atom i => exact le i
  | tensor t u l r => exact add_le_add l r
  | blocks w t u l r => exact blend_mono (unit ..) l r

theorem scale (f d : ι → ℝ) (c : ℝ) (t : Tree ι) :
    charge f (fun i => c*d i) t = c * charge f d t := by
  induction t with
  | atom i => rfl
  | tensor t u l r => simp only [charge,l,r,mul_add]
  | blocks w t u l r => simp only [charge,l,r,blend]; ring

theorem size_ge (f : ι → ℝ) (t : Tree ι) : 1 ≤ size f t := by
  unfold size
  induction t with
  | atom i => exact le_refl _
  | tensor t u l r => simp only [charge]; linarith
  | blocks w t u l r =>
    have h := blend_mono (unit w (val f t) (val f u)) l r
    simp only [charge,blend] at h ⊢
    linarith

theorem uniform {f p : ι → ℝ} {a : ℝ} (low : ∀ i, f i - p i ≤ a) (t : Tree ι) :
    val f t - val p t ≤ a * size f t := by
  refine (loss low t).trans_eq ?_
  simpa only [mul_one,size] using scale f (fun _ => 1) a t

end
end Tree
end V88.Stable
