import V88.AscentStep

/-! A family of short-form tests with arbitrary exponential precision
can be multiplied over any fixed finite index set. At each stage the
height exponent is chosen after that stage's precision request. -/
namespace V88.Ascent
open Finset Filter
noncomputable section

variable {X : ℕ → Type} [∀ n, Fintype (X n)] {I R : Type} [Fintype I] [DecidableEq I]
  [NormedCommRing R] [NormOneClass R]
  (D : ∀ n, X n → R) (G : ∀ _i : I, ∀ n, (X n → R) → Prop)

def stages (B : ℝ) (s : Finset I) : Prop :=
  ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n in atTop, ∃ f : I → X n → R,
    (∀ i ∈ s, G i n (f i)) ∧ (∀ i ∉ s, f i = D n) ∧
    (∀ i x, ‖f i x‖ ≤ M^n) ∧ sees (B^n) (tensor f) (tensor (fun _ : I => D n))

def available : Prop :=
  ∀ (i : I) (S : ℝ), 1 ≤ S → ∃ M : ℝ, 1 ≤ M ∧
    ∀ᶠ n in atTop, ∃ u : X n → R, G i n u ∧ (∀ x, ‖u x‖ ≤ M^n) ∧ sees (S^n) u (D n)

variable {Q B : ℝ}

theorem insert_stage (q : 1 ≤ Q) (b : 1 ≤ B)
    (size : ∀ n, (Fintype.card (X n) : ℝ) ≤ Q^n) (can : available D G)
    {s : Finset I} {i : I} (fresh : i ∉ s) (ih : stages D G B s) :
    stages D G B (insert i s) := by
  obtain ⟨M,hm,sys⟩ := ih
  let S := Q^(Fintype.card I)*(B*M^(Fintype.card I))
  have hs : 1 ≤ S := one_le_mul_of_one_le_of_one_le (one_le_pow₀ q)
    (one_le_mul_of_one_le_of_one_le b (one_le_pow₀ hm))
  obtain ⟨N,hn,factor⟩ := can i S hs
  refine ⟨max M N,hm.trans (le_max_left ..),?_⟩
  filter_upwards [sys,factor] with n prior more
  obtain ⟨f,good,other,hf,seen⟩ := prior
  obtain ⟨u,ok,hu,kill⟩ := more
  let g := Function.update f i u
  have yes : g i = u := Function.update_self ..
  have no (j) (hne : j ≠ i) : g j = f j := Function.update_of_ne hne ..
  refine ⟨g,?_,?_,?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|e
    · rwa [yes]
    · rw [no j (by rintro rfl; contradiction)]
      exact good j e
  · intro j hj
    simp only [mem_insert,not_or] at hj
    exact (no j hj.1).trans (other j hj.2)
  · intro j x
    by_cases h : j = i
    · rw [h,yes]
      exact (hu x).trans (pow_le_pow_left₀ (by linarith) (le_max_right ..) _)
    · rw [no j h]
      exact (hf j x).trans (pow_le_pow_left₀ (by linarith) (le_max_left ..) _)
  · exact replace_leg (by have := one_le_pow₀ (n := n) b; linarith) (one_le_pow₀ hm) i
      (fun j h => (no j h).symm) hf (budget (I := I) (by linarith) hm (size n))
      (by rwa [yes,other i fresh]) seen

theorem staged (q : 1 ≤ Q) (b : 1 ≤ B)
    (size : ∀ n, (Fintype.card (X n) : ℝ) ≤ Q^n) (can : available D G)
    (small : ∀ n x, ‖D n x‖ ≤ 1) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n in atTop, ∃ f : I → X n → R, (∀ i, G i n (f i)) ∧
      (∀ i x, ‖f i x‖ ≤ M^n) ∧ sees (B^n) (tensor f) (tensor (fun _ : I => D n)) := by
  have all (s : Finset I) : stages D G B s := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨1,le_rfl,Eventually.of_forall fun n => ⟨fun _ => D n,by simp,
        fun _ _ => rfl,fun _ x => by simpa using small n x,fun _ _ h => h⟩⟩
    | insert i s hi ih => exact insert_stage D G q b size can hi ih
  obtain ⟨M,hm,sys⟩ := all univ
  refine ⟨M,hm,?_⟩
  filter_upwards [sys] with n h
  obtain ⟨f,good,_,hf,seen⟩ := h
  exact ⟨f,fun i => good i (mem_univ i),hf,seen⟩

end
end V88.Ascent
