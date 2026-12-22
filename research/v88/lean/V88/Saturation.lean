import V88.Thresholds

/-! Auxiliary product criterion for the largest feasible margin, expressed
as an equivalence at every real threshold. Ordered products suffice. -/

noncomputable section

open Set

namespace V88.Selection

section Algebra

variable {X V T : Type*} [Monoid T] (A : T → Finset V → X → ℝ)
  (add : ∀ a b J x, A (a*b) J x = A a J x + A b J x)

include add

theorem power (a : T) (n : ℕ) (J : Finset V) (x : X) :
    A (a^n) J x = (n:ℝ) * A a J x := by
  induction n with
  | zero =>
    have e := add (1:T) 1 J x
    rw [one_mul] at e
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ n ih =>
    rw [pow_succ, add, ih, Nat.cast_succ]
    ring

omit add in
def demand (t : T) (c : ℝ) (i : Option T) (J : Finset V) (x : X) : ℝ :=
  match i with
  | none => A t J x - c
  | some z => A z J x

theorem pack (t : T) (c : ℝ) {L : Type*} (i : L → Option T) (k : L → ℕ)
    (s : Finset L) : ∃ (m : ℕ) (z : T), ∀ J x,
    (∑ j ∈ s, (k j : ℝ) * demand A t c (i j) J x) = A (t^m*z) J x - (m:ℝ)*c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,1,fun J x => ?_⟩
    simp only [Finset.sum_empty, add, power A add t, Nat.cast_zero, zero_mul, zero_add,
      sub_zero]
    simpa using (power A add 1 0 J x).symm
  | @insert j s hj ih =>
    obtain ⟨m,z,h⟩ := ih
    cases e : i j with
    | none =>
      refine ⟨k j + m,z,fun J x => ?_⟩
      rw [Finset.sum_insert hj, e, h, add, add, power A add, power A add, Nat.cast_add]
      simp only [demand]
      ring
    | some y =>
      refine ⟨m,y^(k j)*z,fun J x => ?_⟩
      rw [Finset.sum_insert hj, e, h, add, add, add, power A add y]
      simp only [demand]
      ring

end Algebra

variable {X V T : Type*} [TopologicalSpace X] [Monoid T] {K : Set X}

/-- A feasible choice attaining c at t exists precisely when each product
t^m*z separately reaches m*c, with every finite set of charged places.
The case m=0 includes the tests for existence. -/
theorem threshold_iff (A : T → Finset V → X → ℝ)
    (add : ∀ a b J x, A (a*b) J x = A a J x + A b J x)
    (hk : IsCompact K)
    (hc : ∀ a J, Continuous (A a J))
    (hm : ∀ a x, x ∈ K → Antitone (fun J => A a J x))
    (mix : ∀ x ∈ K, ∀ y ∈ K, ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r+s=1 →
      ∃ z ∈ K, ∀ a J, A a J z = r * A a J x + s * A a J y)
    (t : T) (c : ℝ) :
    (∃ x ∈ K, (∀ a J, 0 ≤ A a J x) ∧ (∀ J, c ≤ A t J x)) ↔
      ∀ (m : ℕ) (z : T) (J : Finset V), ∃ x ∈ K, (m:ℝ)*c ≤ A (t^m*z) J x := by
  constructor
  · rintro ⟨x,hx,hp,ht⟩ m z J
    refine ⟨x,hx,?_⟩
    rw [add, power A add]
    exact (mul_le_mul_of_nonneg_left (ht J) (Nat.cast_nonneg m)).trans
      (le_add_of_nonneg_right (hp z J))
  intro test
  have hc' (i : Option T) (J : Finset V) : Continuous (demand A t c i J) := by
    cases i with
    | none => exact (hc t J).sub continuous_const
    | some z => exact hc z J
  have hm' (i : Option T) (x : X) (hx : x ∈ K) :
      Antitone (fun J => demand A t c i J x) := by
    cases i with
    | none => exact fun _ _ h => sub_le_sub (hm t x hx h) (le_refl c)
    | some z => exact hm z x hx
  have mix' : ∀ x ∈ K, ∀ y ∈ K, ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r+s=1 →
      ∃ z ∈ K, ∀ i J, demand A t c i J z =
        r * demand A t c i J x + s * demand A t c i J y := by
    intro x hx y hy r s hr hs he
    obtain ⟨z,hz,hz'⟩ := mix _ hx _ hy r s hr hs he
    refine ⟨z,hz,fun i J => ?_⟩
    cases i with
    | none =>
      simp only [demand, hz']
      linear_combination c * he
    | some a => exact hz' a J
  have sel := simultaneous (demand A t c) hk hc' hm' mix'
  have exists_all : ∃ x ∈ K, ∀ i J, 0 ≤ demand A t c i J x := by
    apply sel.mpr
    intro L _ i k J
    obtain ⟨m,z,he⟩ := pack A add t c i k Finset.univ
    obtain ⟨x,hx,ht⟩ := test m z J
    exact ⟨x,hx,(he J x).symm ▸ sub_nonneg.mpr ht⟩
  obtain ⟨x,hx,hp⟩ := exists_all
  exact ⟨x,hx,fun a J => hp (some a) J,fun J => sub_nonneg.mp (hp none J)⟩

end V88.Selection
