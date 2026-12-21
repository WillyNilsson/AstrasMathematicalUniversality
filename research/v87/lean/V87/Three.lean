import V87.Return

/-!
Three equiprobable outcomes and the three yes/no questions "was it i?".
The five readings (including full and constant) cannot be realized in
a real inner product space when the lower bound is imposed.
-/

open Function Finset Real ModP
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.PeriodBounds.TemperatureCalibration
open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open scoped BigOperators

namespace V87.Three

/-- The three questions. -/
def test (i j : Fin 3) : Bool := decide (i = j)

theorem score (i : Fin 3) :
    univ.entropy (test i) = log 3 - (2 / 3) * log 2 := by
  have count (j : Fin 3) :
      #(univ.fibre (test i) j) = if i = j then 1 else 2 := by
    have eq : univ.fibre (test i) j = univ.filter (fun x => test i x = test i j) := by
      ext; simp
    rw [eq]
    fin_cases i <;> fin_cases j <;> decide
  unfold Finset.entropy
  rw [expect_eq_sum_div_card, Fin.sum_univ_three]
  simp only [surprisal_eq_log_sub (mem_univ _), count, card_univ, Fintype.card_fin]
  fin_cases i <;> norm_num <;> ring

private theorem id_score : univ.entropy (id : Fin 3 → Fin 3) = log 3 := by
  simpa using Discrete.isBalanced_id.entropy_eq (Γ := Fin 3)

theorem full {i j : Fin 3} (ne : i ≠ j) :
    univ.entropy (fun t => (test i t, test j t)) = log 3 := by
  have inj : Injective (fun t => (test i t, test j t)) := by
    intro x y
    fin_cases i <;> fin_cases j <;> first | contradiction | (fin_cases x <;> fin_cases y <;> decide)
  rw [← id_score]
  exact le_antisymm (Finset.entropy_le_of_factorsThrough fun _ _ e => congrArg (fun t => (test i t, test j t)) e)
    (Finset.entropy_le_of_factorsThrough fun _ _ e => inj e)

/-- Lower bound, in nats, for any two distinct questions. -/
theorem apart (X : Type*) [CatZeroCone X] [EntropyCone X] {i j : Fin 3} (ne : i ≠ j) :
    4 / 3 * log 2 ≤ dist (infoComp X (test i)) (infoComp X (test j)) ^ 2 := by
  have h := finite_pair X (test i) (test j)
  rw [full ne, score i, score j] at h
  linarith

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a real inner product space the sum of three squared distances
is at most three times the sum of squared distances to any common centre. -/
private theorem scatter (x y z p : E) :
    dist x y ^ 2 + dist y z ^ 2 + dist z x ^ 2 ≤
      3 * (dist x p ^ 2 + dist y p ^ 2 + dist z p ^ 2) := by
  have h := sq_nonneg ‖x - p + (y - p) + (z - p)‖
  simp only [dist_eq_norm, norm_add_sq_real, norm_sub_sq_real,
    inner_add_left, inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm p x, real_inner_comm p y, real_inner_comm p z, real_inner_comm x z] at *
  linarith

private theorem midpoint (x w j : E)
    (h : dist x w ^ 2 + dist x j ^ 2 = dist w j ^ 2) :
    dist x ((2 : ℝ)⁻¹ • (w + j)) ^ 2 = dist w j ^ 2 / 4 := by
  simp only [dist_eq_norm, norm_sub_sq_real, real_inner_smul_right,
    inner_add_right, norm_smul, Real.norm_eq_abs, mul_pow, norm_add_sq_real] at *
  norm_num
  linarith

/-- The five-point obstruction. The midpoint would put all three
questions on a common sphere too small for their separation. -/
theorem impossible (q : Fin 3 → E) (w j : E) (scale : dist w j ^ 2 = log 3)
    (py : ∀ i, dist (q i) w ^ 2 + dist (q i) j ^ 2 = dist w j ^ 2)
    (sep : ∀ i k, i ≠ k → 4 / 3 * log 2 ≤ dist (q i) (q k) ^ 2) : False := by
  have h := scatter (q 0) (q 1) (q 2) ((2 : ℝ)⁻¹ • (w + j))
  rw [midpoint _ _ _ (py 0), midpoint _ _ _ (py 1), midpoint _ _ _ (py 2), scale] at h
  have strict := log_lt_log (by norm_num : (0 : ℝ) < 3 ^ 9) (by norm_num : (3 : ℝ) ^ 9 < 2 ^ 16)
  rw [log_pow, log_pow] at strict
  norm_num at strict
  linarith [sep 0 1 (by decide), sep 1 2 (by decide), sep 2 0 (by decide)]

/-- There is no isometric embedding of the information families on these
three atoms into any real inner product space. Completeness is not used. -/
theorem no_embedding (X : Type*) [CatZeroCone X] [EntropyCone X]
    (e : CenteredFamily X (Fin 3) → E) (iso : Isometry e) : False := by
  let j := infoComp X (id : Fin 3 → Fin 3)
  let q := fun i => infoComp X (test i)
  apply impossible (e ∘ q) (e 0) (e j)
  · rw [iso.dist_eq, dist_comm, ← CatZeroCone.norm_def, norm_infoComp_sq, id_score]
  · intro i
    have ht := uniform_uniformVariable (Fin 3)
    have h := refinement X (ht.dependsOnFinite.comp id)
      (G := test i ∘ uniformVariable (Fin 3)) (fun _ _ h => congrArg (test i) h)
    rw [← infoComp_apply _ ht, ← infoComp_apply _ ht, CenteredFamily.dist_apply,
      ht.entropy_comp, ht.entropy_comp] at h
    simp only [comp_apply, iso.dist_eq]
    rw [← CatZeroCone.norm_def, dist_comm (q i) j, dist_comm 0 j, ← CatZeroCone.norm_def]
    unfold q j
    rw [h, norm_infoComp_sq, norm_infoComp_sq]
    ring
  · intro i k ne
    simpa only [comp_apply, iso.dist_eq, q] using apart X ne

end

end V87.Three
