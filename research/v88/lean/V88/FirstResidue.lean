import V88.FirstPath

/-! Exact integer multiples in the whole high-degree sum. -/
namespace V88.ReverseCut
open Finset Ports
noncomputable section

variable {X A B : Type} [Fintype X] [Fintype A] [AddCommGroup A] [Fintype B] [DecidableEq B]

def tally (T : Fin 3 → Box A) (e : Fin n → Route X A B)
    (c : Fin n → Choice A) (x : X) (z : Fin n → X) (i : Fin n) (j : Fin 3) : ℝ :=
  atPath e c x z i (T j)

def eye [DecidableEq A] (i j : Pair A) : ℝ := if i = j then 1 else 0
def Valid [DecidableEq A] (T : Fin 3 → Box A) : Prop :=
  (∀ i j, T 0 i j + T 1 i j + T 2 i j = eye i j) ∧ (∀ i j, ∃ z : ℤ, T 2 i j = 2*z)

def Multiple (b : ℕ) (x : ℝ) : Prop := ∃ z : ℤ, x = 2^b * (z : ℝ)

theorem Multiple.sum {D : Type} [Fintype D] {b : ℕ} (f : D → ℝ)
    (h : ∀ i, Multiple b (f i)) : Multiple b (∑ i, f i) := by
  unfold Multiple at *
  choose z hz using h
  exact ⟨∑ i, z i, by simp [hz,mul_sum]⟩

omit [Fintype X] [Fintype A] [Fintype B] in
theorem local_sign (e : Route X A B) (c : Choice A) (x y : X) :
    ∃ (s : ℤ) (i j : Pair A), ∀ T : Box A, cell e T c x y = s * T i j := by
  let i := (e x).2 + c.1
  let j := (e y).2 + c.1
  by_cases he : (e x).1 = (e y).1
  · have hs : (phase c.2 (read (e x).2) * phase c.2 (read (e y).2))^2 = 1 := by
      rw [mul_pow,phase_sq,phase_sq,mul_one]
    rcases sq_eq_one_iff.mp hs with h|h
    · refine ⟨1,i,j,fun T => ?_⟩
      simp only [cell,he,ite_true,gate,Int.cast_one,i,j]
      linear_combination T ((e x).2+c.1) ((e y).2+c.1) * h
    · refine ⟨-1,i,j,fun T => ?_⟩
      simp only [cell,he,ite_true,gate,Int.cast_neg,Int.cast_one,i,j]
      linear_combination T ((e x).2+c.1) ((e y).2+c.1) * h
  · exact ⟨0,i,j,by simp [cell,he]⟩

omit [Fintype X] [Fintype A] [Fintype B] in
theorem local_data [DecidableEq A] {T : Fin 3 → Box A} (h : Valid T)
    (e : Route X A B) (c : Choice A) (x y : X) :
    ∃ (a g : ℤ), g ∈ Ideal.span ({2} : Set ℤ) ∧
      cell e (T 0) c x y + cell e (T 1) c x y = (a : ℝ) ∧
      cell e (T 2) c x y = (g : ℝ) ∧
      cell e eye c x y = cell e (T 0) c x y+cell e (T 1) c x y+cell e (T 2) c x y := by
  obtain ⟨s,i,j,hs⟩ := local_sign e c x y
  obtain ⟨z,hz⟩ := h.2 i j
  refine ⟨s*((if i = j then 1 else 0)-2*z),2*(s*z),Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),?_⟩
  have t := h.1 i j
  have h₀ : T 0 i j + T 1 i j = eye i j-2*z := by linarith
  simp only [hs,hz,← mul_add,h₀,eye]
  push_cast
  ring_nf
  simp

omit [Fintype X] [Fintype A] [Fintype B] in
theorem path_high [DecidableEq A] {n : ℕ} {T : Fin 3 → Box A} (h : Valid T)
    (e : Fin n → Route X A B) (c : Fin n → Choice A) (x : X) (z : Fin n → X) (b : ℕ) :
    Multiple b (∑ w, if b ≤ count w 2 then part (tally T e c x z) w else 0) := by
  choose a g hg ha hv _ using fun i : Fin n =>
    local_data h (e i) (c i) (leg x z i.castSucc) (z i)
  obtain ⟨v,hv',sum⟩ := high (Int.castRingHom ℝ) (tally T e c x z) a g hg ha hv b
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hv'
  obtain ⟨u,rfl⟩ := hv'
  exact ⟨u,by simpa using sum⟩

end
end V88.ReverseCut
