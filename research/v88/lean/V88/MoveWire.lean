import V88.MoveKeep

/-! A liminf hypothesis separately for each direction suffices.
Distances may depend on the starting point. -/
namespace V88.Move
open Finset Shift
noncomputable section

theorem portion {d : Cost} {s : ℝ} (h : Cap d s) {r R : ℝ} (m : ℕ)
    (hr : r ≤ R) (hm : 2*m*r-r ≤ R) :
    (∑ i ∈ range m, lossX d s r (2*i*r) 0) ≤ lossX d s R 0 0 := by
  let f (i : ℕ) : Point := (2*i*r-r,0)
  have he (i : ℕ) :
      lossX d s r (2*i*r) 0 = 2*s*r - d (f i) (f (i+1)) := by
    simp only [lossX,f,Nat.cast_succ]
    ring_nf
  simp only [he,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  simp only [lossX,zero_sub,zero_add]
  have z := h.chain (-R,0) (R,0) f m
  have a : d (-R,0) (f 0) ≤ s*(R-r) := by
    have q := h.line (-R) (-r) 0
    rw [abs_of_nonpos (by linarith)] at q
    simpa [f,sub_eq_add_neg,add_comm] using q
  have b : d (f m) (R,0) ≤ s*(R-(2*m*r-r)) := by
    have q := h.line (2*m*r-r) R 0
    rwa [abs_of_nonpos (by linarith),neg_sub] at q
  linarith only [a,b,z]

variable {G X : Type*} [AddCommMonoid G] [AddAction G X]

theorem wire (d : X → Cost) {s r : ℝ} (hr : 0 < r) (cap : ∀ x, Cap (d x) s)
    (g : G) (f : X → ℝ)
    (act : ∀ x i, f (((i:ℕ) • g) +ᵥ x) = lossX (d x) s r (2*i*r) 0)
    (sub : ∀ x, ∀ e : ℝ, 0 < e → ∀ M : ℝ,
      ∃ R : ℝ, M < R ∧ lossX (d x) s R 0 0 < e*R) :
    Cheap g f := by
  intro ε p x
  obtain ⟨R,a,b⟩ := sub x (ε/(4*r)) (by positivity) (4*r)
  let m := ⌊R/(2*r)⌋₊
  have t : 0 < R := by linarith
  have hm : (m:ℝ)*(2*r) ≤ R :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have u : R < ((m:ℝ)+1)*(2*r) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have v : ε/(4*r)*R ≤ m*ε := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left
      (show R ≤ m*(4*r) by linarith only [a,u]) p.le]
  refine ⟨m,?_⟩
  simp only [line,act]
  exact lt_of_le_of_lt (portion (cap x) m (by linarith) (by linarith)) (b.trans_le v)

end
end V88.Move
