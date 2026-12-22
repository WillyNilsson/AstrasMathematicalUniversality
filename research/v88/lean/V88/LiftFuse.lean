import V88.LowerMark

/-! If two candidates fail the requested upper bound on different
tensors, direct sums of suitably chosen powers combine the failures.
The overhead may depend arbitrarily on the two original supports. -/
namespace V88.LiftOrder
open Finset
noncomputable section

theorem tune {x a : ℝ} (px : 0 ≤ x) (lt : x < a) (C : ℝ) :
    ∃ R : ℝ, ∀ T : ℝ, R ≤ T → ∃ n : ℕ, n*x+C < T ∧ T ≤ n*a := by
  have pa : 0 < a := px.trans_lt lt
  have pd : 0 < a-x := by linarith
  refine ⟨max 1 ((x+C+1)*a/(a-x)),fun T h => ?_⟩
  have p : 0 < T := lt_of_lt_of_le zero_lt_one ((max_le_iff.mp h).1)
  have bd := (div_le_iff₀ pd).mp (max_le_iff.mp h).2
  refine ⟨⌈T/a⌉₊,?_,(div_le_iff₀ pa).mp (Nat.le_ceil _)⟩
  have c := Nat.ceil_lt_add_one (div_nonneg p.le pa.le)
  have l := mul_le_mul_of_nonneg_right c.le px
  apply lt_of_le_of_lt (add_le_add_left l C)
  apply (mul_lt_mul_iff_left₀ pa).mp
  field_simp
  nlinarith

variable {X I : Type*}

structure Fuse (f : X → ℝ) (g : I → X → ℝ) : Prop where
  nn : ∀ x, 0 ≤ f x
  pair : ∀ x y, ∃ C : ℝ, ∀ n m : ℕ, ∃ z, f z ≤ max (n*f x) (m*f y) + C ∧
    ∀ i, max (n*g i x) (m*g i y) ≤ g i z

variable {f : X → ℝ} {g : I → X → ℝ} (a : Fuse f g)
def fails (f : X → ℝ) (g : I → X → ℝ) (s : Set I) :=
  ∃ x t, f x < t ∧ ∀ i ∈ s, t ≤ g i x

include a
theorem combine {s t : Set I} (hs : fails f g s) (ht : fails f g t) :
    fails f g (s ∪ t) := by
  obtain ⟨x,l,hx,low⟩ := hs
  obtain ⟨y,r,hy,high⟩ := ht
  obtain ⟨C,c⟩ := a.pair x y
  obtain ⟨L,hL⟩ := tune (a.nn x) hx C
  obtain ⟨R,hR⟩ := tune (a.nn y) hy C
  obtain ⟨n,ln,un⟩ := hL _ (le_max_left L R)
  obtain ⟨m,lm,um⟩ := hR _ (le_max_right L R)
  obtain ⟨z,bd,cz⟩ := c n m
  refine ⟨z,max L R,bd.trans_lt (by rw [← max_add_add_right]; exact max_lt ln lm),?_⟩
  intro i hi
  apply le_trans _ (cz i)
  rcases hi with h|h
  · exact le_max_of_le_left (un.trans (mul_le_mul_of_nonneg_left (low i h) (by positivity)))
  · exact le_max_of_le_right (um.trans (mul_le_mul_of_nonneg_left (high i h) (by positivity)))

end
end V88.LiftOrder
