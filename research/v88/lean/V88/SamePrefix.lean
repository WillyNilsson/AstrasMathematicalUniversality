import V88.SamePull
import V88.SameNorm

/-! Staged factors on one alphabet. Each step needs accuracy only
against the previously installed factors. -/
namespace V88.Repeat
open Finset Ascent ReadRank
noncomputable section

variable {X : Type} [Fintype X] {n T : ℕ}

def mix (D : X → ℤ) (U : Fin n → X → ℤ) (s : ℕ) (j : Fin n) :=
  if j.val < s then U j else D

def prior (M : Fin n → ℕ) (i : Fin n) := ∏ j ∈ Iio i, M j

theorem ordered (D : X → ℤ) (U : Fin n → X → ℤ) (M : Fin n → ℕ)
    (tiny : ∀ x, |D x| ≤ 1) (height : ∀ i x, |U i x| ≤ M i)
    (step : ∀ i, transfers (U i) D (T*prior M i)) :
    transfers (tensor U) (pure n D) T := by
  classical
  have iter (s : ℕ) (le : s ≤ n) : transfers (tensor (mix D U s)) (pure n D) T := by
    induction s with
    | zero =>
      have e : mix D U 0 = fun _ => D := by funext j; simp [mix]
      rw [e]
      exact fun _ _ z => z
    | succ s ih =>
      let i : Fin n := ⟨s,le⟩
      let f (j : Fin n) := if j < i then M j else 1
      refine replace i (mix D U s) _ ?_ f ?_ ?_ _ (ih (by omega))
      · intro j ne
        have h : j.val ≠ s := fun e => ne (Fin.ext e)
        have test : j.val < s+1 ↔ j.val < s := by omega
        simp only [mix,test]
      · intro j _ x
        by_cases h : j.val < s
        · have e : j < i := h
          simpa [mix,f,h,e] using height j x
        · have e : ¬ j < i := h
          simpa [mix,f,h,e] using tiny x
      · have p : ∏ j ∈ univ.erase i, f j = prior M i := by
          unfold f prior
          rw [← prod_filter]
          have e : (univ.erase i).filter (fun j => j < i) = Iio i := by
            ext j
            simp only [mem_filter,mem_erase,mem_univ,and_true,mem_Iio]
            exact and_iff_right_of_imp (fun h => h.ne)
          rw [e]
        simpa [p,mix,i] using step i
  have full : mix D U n = U := by funext j; simp [mix]
  simpa only [full] using iter n le_rfl

theorem repeat_one {b : ℤ} {H : ℕ} (p : 0 < b) (D : X → ℤ)
    (U : Fin n → X → ℤ) (M : Fin n → ℕ)
    (tiny : ∀ x, |D x| ≤ 1) (height : ∀ i x, |U i x| ≤ M i)
    (step : ∀ i, transfers (U i) D (n^n*T*prior M i))
    (top : ∀ i, M i ≤ H) (wide : ((n^n*T*H^n:ℕ):ℤ) < b) :
    transfers (pure n (pack b U)) (pure n D) T :=
  same p U D (fun i x => (height i x).trans (by exact_mod_cast top i)) wide
    (ordered D U M tiny height step)

end
end V88.Repeat
