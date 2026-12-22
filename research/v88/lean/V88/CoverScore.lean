import V88.SixSlope

/-! A cover partitions the preimages of the six marks into two
disjoint finite sets. The hypotheses here are the resulting finite
data. Existence of the covers is a separate geometric argument. -/
namespace V88.Contact
open SixPoint Finset
noncomputable section

structure Reading (ι : Type*) where
  left : Finset ι
  right : Finset ι
  separate : Disjoint left right
  degree : ℝ
  pos : 0 < degree
  first : ℝ
  second : ℝ
  missing : ℝ
  nonneg : 0 ≤ second
  ram : first + second ≤ 2*degree-2
  arch : 0 ≤ missing

namespace Reading
variable {ι J : Type*}

def density (X : Reading ι) (w : ι → ℝ) : ℝ :=
  3 + 3*τ - ((X.first + ∑ i ∈ X.left, w i) +
    τ*(X.second + ∑ i ∈ X.right, w i))/X.degree

def score (X : Reading ι) (w : ι → ℝ) :=
  X.degree*(critical*(1-X.missing)-X.density w)

theorem identity (X : Reading ι) (w : ι → ℝ) :
    X.score w =
      (∑ i ∈ X.left, w i) + X.first + τ*(X.second + ∑ i ∈ X.right, w i)
        -2*X.degree - X.degree*critical*X.missing := by
  have hp := X.pos
  unfold score density critical
  field_simp
  ring

theorem upper [DecidableEq ι] (X : Reading ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    X.score w ≤ (∑ i ∈ X.left ∪ X.right, w i)-2 := by
  rw [identity,sum_union X.separate]
  have h := mul_le_mul_of_nonneg_right τ_lt.le
    (add_nonneg X.nonneg (sum_nonneg (s := X.right) fun i _ => hw i))
  have p := mul_nonneg (mul_nonneg X.pos.le (show 0 ≤ critical by linarith [critical_pos]))
    X.arch
  linarith [X.ram]

theorem lower (X : Reading ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (I : Finset ι) (sub : I ⊆ X.left) (full : X.first = 2*X.degree-2)
    (safe : X.missing = 0) : (∑ i ∈ I, w i)-2 ≤ X.score w := by
  rw [identity,full,safe]
  have h := mul_nonneg τ_pos.le
    (add_nonneg X.nonneg (sum_nonneg (s := X.right) fun i _ => hw i))
  linarith [sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hw i)]

/-- Equality of the two systems of upper bounds. Does not
presuppose summability or a bound on total mass. -/
theorem sharp (F : J → Reading ι)
    (covers : ∀ I : Finset ι, ∃ j, I ⊆ (F j).left ∧
      (F j).first = 2*(F j).degree-2 ∧ (F j).missing = 0)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (B : ℝ) :
    (∀ j, (F j).score w ≤ B) ↔ (∀ I : Finset ι, ∑ i ∈ I, w i ≤ B+2) := by
  classical
  constructor
  · intro h I
    obtain ⟨j,s,r,a⟩ := covers I
    linarith [lower (F j) w hw I s r a,h j]
  intro h j
  linarith [upper (F j) w hw,h ((F j).left ∪ (F j).right)]

theorem criterion (F : J → Reading ι)
    (covers : ∀ I : Finset ι, ∃ j, I ⊆ (F j).left ∧
      (F j).first = 2*(F j).degree-2 ∧ (F j).missing = 0)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∀ j, critical*(1-(F j).missing) ≤ (F j).density w) ↔
      (∀ I : Finset ι, ∑ i ∈ I, w i ≤ 2) := by
  have h := sharp F covers w hw 0
  rw [zero_add] at h
  rw [← h]
  apply forall_congr'
  intro j
  rw [score,← mul_zero (F j).degree,mul_le_mul_iff_right₀ (F j).pos,sub_nonpos]

end Reading
end
end V88.Contact
