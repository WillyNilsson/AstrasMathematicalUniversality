import V88.FirstGate

/-! A gate can occupy any two active wires. The passive coordinate
can include all inputs, so its energy can be a squared Frobenius norm. -/
namespace V88.ReverseCut
open Finset
open scoped Classical
noncomputable section

local instance (priority := high) : DecidableEq Bool :=
  fun i j => Classical.propDecidable (i = j)

abbrev Choice (A : Type) := Pair A × Mask A
abbrev Box (A : Type) := Pair A → Pair A → ℝ
abbrev Route (X A B : Type) := X ≃ B × Pair A

variable {X A B : Type} [Fintype X] [Fintype A] [AddCommGroup A] [Fintype B]

def step (e : Route X A B) (T : Box A) (c : Choice A) (v : X → ℝ) (i : X) :=
  ∑ j : Pair A, gate T c.2 c.1 (e i).2 j * v (e.symm ((e i).1,j))

def norm2 (v : X → ℝ) := ∑ x, v x ^ 2
def Fits (T : Box A) (a : ℝ) :=
  (∑ i, ∑ j, T i j ^ 2) = Fintype.card (Pair A) * a^2

omit [Fintype X] [Fintype B] in
theorem ideal [DecidableEq A] (e : Route X A B) (c : Choice A) (v : X → ℝ) :
    step e (fun i j => if i = j then 1 else 0) c v = v := by
  ext i
  simp [step,crossing]

omit [Fintype X] [Fintype B] in
theorem layer (T : Box A) {a : ℝ} (h : Fits T a) (v : Pair A → ℝ) :
    (∑ c : Choice A, ∑ i, (∑ j, gate T c.2 c.1 i j * v j)^2) =
     (Fintype.card (Choice A) : ℝ) * a^2 * norm2 v := by
  rw [Fintype.sum_prod_type, show Fintype.card (Choice A) =
      Fintype.card (Pair A) * Fintype.card (Mask A) from Fintype.card_prod ..]
  simp only [Nat.cast_mul]
  have q := energy T v
  rw [h] at q
  refine Eq.trans ?_ (q.trans (by unfold norm2;ring))
  exact sum_congr rfl fun _ _ => sum_comm

omit [AddCommGroup A] in
theorem fibers (e : Route X A B) (v : X → ℝ) :
    norm2 v = ∑ b, norm2 (fun i => v (e.symm (b,i))) := by
  unfold norm2
  rw [← Equiv.sum_comp e.symm (fun i => v i ^ 2), Fintype.sum_prod_type]

theorem apply_layer (e : Route X A B) (T : Box A) {a : ℝ} (h : Fits T a) (v : X → ℝ) :
    (∑ c : Choice A, norm2 (step e T c v)) =
     (Fintype.card (Choice A) : ℝ) * a^2 * norm2 v := by
  simp_rw [fibers e]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro b _
  simpa only [step, Equiv.apply_symm_apply, norm2] using
    layer T h (fun i => v (e.symm (b,i)))

end
end V88.ReverseCut
