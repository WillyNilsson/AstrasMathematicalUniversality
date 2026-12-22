import V88.FirstLane
import V88.FirstAverage

/-! A circuit with an arbitrary finite schedule. One setting simultaneously
controls the real error for all the discarded words in the summed bound. -/
namespace V88.ReverseCut
open Finset
open scoped Classical
noncomputable section

local instance (priority := high) : DecidableEq Bool :=
  fun i j => Classical.propDecidable (i = j)

variable {X A B : Type} [Fintype X] [Fintype A] [AddCommGroup A] [Fintype B]

def run : (n : ℕ) → (Fin n → Route X A B) → (Fin n → Box A) →
    (Fin n → Choice A) → (X → ℝ) → X → ℝ
  | 0, _, _, _, v => v
  | n+1, e, T, c, v =>
    step (e 0) (T 0) (c 0) (run n (Fin.tail e) (Fin.tail T) (Fin.tail c) v)

omit [Fintype X] [Fintype B] in
theorem exact_run [DecidableEq A] (n : ℕ) (e : Fin n → Route X A B)
    (c : Fin n → Choice A) (v : X → ℝ) :
    run n e (fun _ i j => if i = j then 1 else 0) c v = v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,ideal]
    exact ih _ _

theorem circuit (n : ℕ) (e : Fin n → Route X A B) (T : Fin n → Box A)
    (a : Fin n → ℝ) (hv : ∀ i, Fits (T i) (a i)) (v : X → ℝ) :
    (∑ c, norm2 (run n e T c v)) =
      Fintype.card (Fin n → Choice A) * (∏ i, a i)^2 * norm2 v := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    let f := Fin.consEquiv (fun _ : Fin (n+1) => Choice A)
    rw [← Equiv.sum_comp f (fun c => norm2 (run (n+1) e T c v)),
      ← Fintype.card_congr f, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, sum_comm]
    have tail (c : Choice A) (d : Fin n → Choice A) : Fin.tail (f (c,d)) = d := by
      funext i
      simp [Fin.tail,f]
    simp only [run, tail]
    have fst (c : Choice A) (d : Fin n → Choice A) : f (c,d) 0 = c := by simp [f]
    simp_rw [fst,apply_layer (e 0) (T 0) (hv 0), ← mul_sum]
    rw [ih (Fin.tail e) (Fin.tail T) (Fin.tail a) (fun i => hv i.succ),
      Fin.prod_univ_succ]
    simp only [Fin.tail_def]
    ring

theorem good_choice (n : ℕ) (e : Fin n → Route X A B)
    (T : Fin 3 → Box A) (u : Fin 3 → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hf : ∀ i, Fits (T i) (u i)) (v : X → ℝ) (a b : ℝ) :
    ∃ c : Fin n → Choice A,
      (∑ w ∈ few (Fin n) a b, Real.sqrt (norm2 (run n e (T ∘ w) c v))) ≤
        Real.sqrt (norm2 v) * ∑ w ∈ few (Fin n) a b, mass u w := by
  have pos (x : X → ℝ) : 0 ≤ norm2 x := sum_nonneg fun _ _ => sq_nonneg _
  let f (w : Fin n → Fin 3) (c : Fin n → Choice A) :=
    Real.sqrt (norm2 (run n e (T ∘ w) c v))
  rw [mul_sum]
  apply realize _ (fun w => Real.sqrt (norm2 v)*mass u w) f
    (fun w => mul_nonneg (Real.sqrt_nonneg _) (mass_nn u hu w))
  intro w _
  simp only [f,Real.sq_sqrt (pos _), mul_pow]
  rw [circuit n e (T ∘ w) (u ∘ w) (fun i => hf _)]
  simp only [mass,Function.comp_apply]
  exact le_of_eq (by ring)

end
end V88.ReverseCut
