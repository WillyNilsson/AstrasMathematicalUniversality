import V88.ExactPoly

/-! All column polynomials use the same row functions, at most D^m. -/
namespace V88.ExactSupport
open Finset MvPolynomial
open scoped Classical
noncomputable section

variable {Y S : Type} [Fintype S] [Fintype Y]

theorem expand (p : Y → MvPolynomial S ℝ) (D : ℕ)
    (hd : ∀ y i, degreeOf i (p y) < D) :
    ∃ t : Finset (S →₀ ℕ), t.card ≤ D ^ Fintype.card S ∧
      ∀ (u : S → ℝ) y, eval u (p y) =
        ∑ k ∈ t, (∏ i, u i ^ k i) * (p y).coeff k := by
  let t := univ.biUnion (fun y => (p y).support)
  let f : (S →₀ ℕ) → S → ℕ := fun k i => k i
  have hh : Set.MapsTo f ↑t ↑(Fintype.piFinset (fun _ : S => range D)) := by
    intro k hk
    obtain ⟨y,_,hy⟩ := Finset.mem_biUnion.mp hk
    exact Fintype.mem_piFinset.mpr fun i =>
      mem_range.mpr ((monomial_le_degreeOf i hy).trans_lt (hd y i))
  have hi : Function.Injective f := by
    intro k l he
    exact Finsupp.ext (fun i => congrFun he i)
  refine ⟨t,?_,?_⟩
  · simpa only [Fintype.card_piFinset,Finset.card_range,Finset.prod_const,
      Finset.card_univ] using Finset.card_le_card_of_injOn f hh hi.injOn
  · intro u y
    rw [eval_eq']
    have hs : (p y).support ⊆ t :=
      fun _ h => Finset.mem_biUnion.mpr ⟨y,mem_univ _,h⟩
    rw [← Finset.sum_subset hs (by
      intro k _ h
      rw [not_iff_not.mpr mem_support_iff] at h
      simp [not_not.mp h])]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end
end V88.ExactSupport
