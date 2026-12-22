import V88.FirstJoint

/-! A single finite choice at every circuit length with a simultaneous
small real error and a divisible integer error on every coordinate. -/
namespace V88.ReverseCut
open Finset
noncomputable section

variable {X A B : Type} [Fintype X] [Fintype A] [AddCommGroup A] [Fintype B] [DecidableEq A]

theorem entry_le (v : X → ℝ) (x : X) : |v x| ≤ Real.sqrt (norm2 v) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (f := fun i => v i ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ x))

theorem simultaneous {n : ℕ} (e : Fin n → Route X A B)
    {T : Fin 3 → Box A} (valid : Valid T)
    (u : Fin 3 → ℝ) (hu : ∀ i, 0 ≤ u i) (hf : ∀ i, Fits (T i) (u i))
    (v : X → ℤ) (a b : ℝ) :
    ∃ c : Fin n → Choice A, ∀ x : X, ∃ z : ℤ,
      |(v x:ℝ) - (∑ w ∈ many (Fin n) a b, off e T c v x w) - 2^⌈(n:ℝ)*b⌉₊*(z:ℝ)| ≤
        Real.sqrt (norm2 (fun j => (v j : ℝ))) * ∑ w ∈ few (Fin n) a b, mass u w := by
  classical
  obtain ⟨c,h⟩ := good_choice n e T u hu hf (fun j => (v j : ℝ)) a b
  refine ⟨c,fun x => ?_⟩
  obtain ⟨z,hz⟩ := combine e valid c v x a b
  refine ⟨z,?_⟩
  have eq : (v x:ℝ) - (∑ w ∈ many (Fin n) a b, off e T c v x w) -
      2^⌈(n:ℝ)*b⌉₊*(z:ℝ) = ∑ w ∈ few (Fin n) a b, off e T c v x w := by linarith
  rw [eq]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (fun w _ => entry_le (run n e (T ∘ w) c (fun j => (v j : ℝ))) x)).trans h)

end
end V88.ReverseCut
