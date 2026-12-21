import V87.Three

/-!
The contract alone does not force the lower bound. On three symbols all
proper nontrivial partitions have the same entropy. Folding their readings
onto a single one preserves every refinement distance.
-/

open Function Finset Real ModP
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.PeriodBounds.TemperatureCalibration
open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open scoped Classical

namespace V87.Three

variable {α β : Type}

private def single (f : Fin 3 → α) := ∀ i j, f i = f j

/-- All two-cell partitions of three elements isolate one of the symbols. -/
private theorem two_cells (f : Fin 3 → α) (hi : ¬ Injective f) (hs : ¬ single f) :
    ∃ i, ∀ x y, f x = f y ↔ test i x = test i y := by
  by_cases a : f 0 = f 1
  · have b : f 1 ≠ f 2 := by
      intro b
      exact hs (fun i j => by fin_cases i <;> fin_cases j <;> simp <;> grind)
    refine ⟨2, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> norm_num [test] <;> grind
  by_cases b : f 0 = f 2
  · refine ⟨1, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> norm_num [test] <;> grind
  by_cases c : f 1 = f 2
  · refine ⟨0, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> norm_num [test] <;> grind
  exact False.elim (hi (fun {i j} => by fin_cases i <;> fin_cases j <;> simp <;> grind))

/-- A representative for each of the three possible partition sizes. -/
noncomputable def standard (f : Fin 3 → α) : Fin 3 → Fin 3 :=
  if Injective f then id else if single f then fun _ => 0 else fun i => if i = 0 then 1 else 0

private theorem standard_refines {f : Fin 3 → α} {g : Fin 3 → β} (fg : Refines f g) :
    Refines (standard f) (standard g) := by
  intro i j
  by_cases hi : Injective f
  · simp [standard, hi]; grind
  have gi : ¬ Injective g := fun inj => hi (fun _ _ h => inj (fg h))
  by_cases gs : single g
  · simp [standard, gi, gs]
  have hs : ¬ single f := fun h => gs (fun _ _ => fg (h _ _))
  simp [standard, hi, gi, gs, hs]

private theorem standard_score (f : Fin 3 → α) : univ.entropy (standard f) = univ.entropy f := by
  have eq {A B : Type} {v : Fin 3 → A} {w : Fin 3 → B} (h : ∀ i j, v i = v j ↔ w i = w j) :
      univ.entropy v = univ.entropy w :=
    le_antisymm (Finset.entropy_le_of_factorsThrough fun i j => (h i j).mpr)
      (Finset.entropy_le_of_factorsThrough fun i j => (h i j).mp)
  by_cases hi : Injective f
  · exact eq (by simp [standard, hi, hi.eq_iff])
  by_cases hs : single f
  · exact eq (by simp [standard, hi, hs]; exact hs)
  obtain ⟨i, part⟩ := two_cells f hi hs
  have zero : univ.entropy (standard f) = univ.entropy (test 0) := by
    apply eq
    intro x y
    simp only [standard, ite_eq_right hi, ite_eq_right hs]
    fin_cases x <;> fin_cases y <;> decide
  rw [zero, eq part, score, score]

section
local instance digit3 : Digit := ⟨3, by decide⟩
local instance symbols3 : Alphabet (Fin 3) := ⟨1, by simp [Nat.card_eq_fintype_card]; rfl⟩

/-- A folded copy of an actual reading family, using the same space. -/
noncomputable def folded (X : Type*) [CatZeroCone X] [EntropyCone X] (f : Fin 3 → α) :
    CenteredFamily X (Fin 3) := infoComp X (standard f)

/-- Every equation and inequality required by Reaches is still valid. -/
theorem folded_reaches (X : Type*) [CatZeroCone X] [EntropyCone X] :
    Reaches (X := Fin 3) 1 1 (P := CenteredFamily X (Fin 3))
      (fun {_} f => folded X f) := by
  apply Reaches.route (by norm_num)
  intro A B f g h
  unfold folded
  rw [across X _ _ (standard_refines h)]
  simp only [shannon_eq_entropy, standard_score, one_pow, one_mul]

/-- Yet two jointly determining questions collapse. -/
theorem folded_fails (X : Type*) [CatZeroCone X] [EntropyCone X] :
    dist (folded X (test 0)) (folded X (test 1)) ^ 2 <
      (unif (Fin 3)).CE (test 0) (test 1) + (unif (Fin 3)).CE (test 1) (test 0) := by
  have same : standard (test 0) = standard (test 1) := by
    have noninj (i : Fin 3) : ¬ Injective (test i) := by
      intro h
      have := Fintype.card_le_of_injective _ h
      simp at this
    have diff (i : Fin 3) : ¬ single (test i) := by
      intro h
      have h1 := h 0 1
      have h2 := h 0 2
      fin_cases i <;> simp [test] at h1 h2
    simp [standard, noninj, diff]
  rw [Law.CE, Law.CE, Law.H_pair_comm (unif (Fin 3)) (test 1) (test 0)]
  change dist (infoComp X (standard (test 0))) (infoComp X (standard (test 1))) ^ 2 <
    (shannon (test 0 ⊔ᵣ test 1) - shannon (test 1)) +
    (shannon (test 0 ⊔ᵣ test 1) - shannon (test 0))
  simp only [same, dist_self, shannon_eq_entropy]
  have j : univ.entropy (test 0 ⊔ᵣ test 1) = log 3 := full (by decide : (0 : Fin 3) ≠ 1)
  rw [j, score, score]
  linarith [log_pos (by norm_num : (1 : ℝ) < 2)]

end

end V87.Three
