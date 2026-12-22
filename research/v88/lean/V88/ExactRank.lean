import V88.ExactComponent

/-! A trace bound for a matrix given as a short sum of separated terms. -/
namespace V88.ExactSupport
open Finset
noncomputable section

variable {X I : Type} [Fintype X]

theorem trace_bound (t : Finset I) (v b : I → X → ℝ)
    {A B : X → X → ℝ} {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hA : Energy A a) (hB : Energy B c)
    (h : ∀ x y, A x y = ∑ i ∈ t, v i x * b i y) :
    (∑ y, dot (A · y) (B · y)) ≤ t.card * Real.sqrt (a*c) := by
  classical
  induction t using Finset.induction_on generalizing v A with
  | empty => simp [dot,h]
  | @insert j t hj ih =>
    let C := fun x y => away (v j) (A · y) x
    have hh (x y : X) : C x y = ∑ i ∈ t, away (v j) (v i) x * b i y := by
      have he : (A · y) = fun z => ∑ i ∈ insert j t, v i z*b i y := funext (fun z => h z y)
      unfold C
      rw [he,distribute (insert j t) v (fun i => b i y),Finset.sum_insert hj,
        remove,zero_mul,zero_add]
    apply (component ha hc hA hB (v j)).trans
    have hb := ih (fun i => away (v j) (v i)) (deflate ha hA (v j)) hh
    rw [Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add_left hb _

end
end V88.ExactSupport
