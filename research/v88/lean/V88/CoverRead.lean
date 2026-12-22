import V88.CoverScore
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Recover masses from readings when the probe has one prescribed
fiber and the other fibers do not overlap across the chosen probes.
Keep a bound for finite samples with observational error. -/
namespace V88.Contact.Reading
open SixPoint Finset
noncomputable section

variable {ι J : Type*} [DecidableEq ι]

def corrected (X : Reading ι) (w : ι → ℝ) :=
  X.degree*(3+3*τ-X.density w) - X.first - τ*X.second

omit [DecidableEq ι] in
lemma corrected_eq (X : Reading ι) (w : ι → ℝ) :
    X.corrected w = (∑ i ∈ X.left, w i) + τ*∑ i ∈ X.right, w i := by
  have hp := X.pos
  unfold corrected density
  field_simp
  ring

def rest (X : Reading ι) (I : Finset ι) := (X.left \ I) ∪ X.right

theorem isolate (X : Reading ι) (I : Finset ι) (sub : I ⊆ X.left)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Disjoint I (X.rest I) ∧
    0 ≤ X.corrected w - ∑ i ∈ I, w i ∧
    X.corrected w - ∑ i ∈ I, w i ≤ ∑ i ∈ X.rest I, w i := by
  have h := X.separate
  refine ⟨disjoint_union_right.mpr ⟨disjoint_sdiff, h.mono_left sub⟩,?_⟩
  rw [corrected_eq,rest,sum_union (h.mono_left sdiff_subset)]
  have l := sum_sdiff sub (f := w)
  have r := sum_nonneg (s := X.right) fun i _ => hw i
  constructor
  · linarith [sum_nonneg (s := X.left \ I) (fun i _ => hw i),mul_nonneg τ_pos.le r]
  linarith [mul_le_mul_of_nonneg_right τ_lt.le r]

theorem samples (F : J → Reading ι) (I : Finset ι) (T : Finset J)
    (sub : ∀ j ∈ T, I ⊆ (F j).left)
    (sep : (T : Set J).PairwiseDisjoint (fun j => (F j).rest I))
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {M : ℝ} (total : ∀ U : Finset ι, ∑ i ∈ U, w i ≤ M) :
    (∑ j ∈ T, ((F j).corrected w - ∑ i ∈ I, w i)) ≤ M - ∑ i ∈ I, w i := by
  have aux (j : J) (hj : j ∈ T) := isolate (F j) I (sub j hj) w hw
  have dis := (disjoint_biUnion_right I T (fun j => (F j).rest I)).mpr
    fun j hj => (aux j hj).1
  have s := total (I ∪ T.biUnion (fun j => (F j).rest I))
  rw [sum_union dis,sum_biUnion sep] at s
  apply le_trans (sum_le_sum (fun j hj => (aux j hj).2.2))
  linarith

theorem noisy (F : J → Reading ι) (I : Finset ι) (T : Finset J)
    (sub : ∀ j ∈ T, I ⊆ (F j).left)
    (sep : (T : Set J).PairwiseDisjoint (fun j => (F j).rest I))
    (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i)
    {M ε : ℝ} (total : ∀ U : Finset ι, ∑ i ∈ U, z i ≤ M)
    (err : ∀ j ∈ T, (F j).corrected w ≤ (F j).corrected z + ε) :
    T.card * ((∑ i ∈ I, w i)-(∑ i ∈ I, z i)-ε) ≤ M - ∑ i ∈ I, z i := by
  apply le_trans _ (samples F I T sub sep z hz total)
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro j hj
  linarith [(isolate (F j) I (sub j hj) w hw).2.1,err j hj]

theorem compare (F : J → Reading ι) (I : Finset ι)
    (many : ∀ n : ℕ, ∃ T : Finset J, n ≤ T.card ∧
      (∀ j ∈ T, I ⊆ (F j).left) ∧
      (T : Set J).PairwiseDisjoint (fun j => (F j).rest I))
    (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i)
    {M : ℝ} (total : ∀ U : Finset ι, ∑ i ∈ U, z i ≤ M)
    (similar : ∀ j, (F j).density z ≤ (F j).density w) :
    ∑ i ∈ I, w i ≤ ∑ i ∈ I, z i := by
  by_contra! h
  have hpos := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt ((M - ∑ i ∈ I, z i)/((∑ i ∈ I, w i)-(∑ i ∈ I, z i)))
  obtain ⟨T,ge,s,d⟩ := many n
  have hn' := (div_lt_iff₀ hpos).mp (hn.trans_le (Nat.cast_le.mpr ge))
  have aux (j : J) (_ : j ∈ T) : (F j).corrected w ≤ (F j).corrected z + 0 := by
    unfold corrected
    linarith [mul_le_mul_of_nonneg_left (similar j) (F j).pos.le]
  have lee := noisy F I T s d w z hw hz total aux
  rw [sub_zero] at lee
  exact hn'.not_ge lee

end
end V88.Contact.Reading
