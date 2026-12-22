import V88.MarkerGrid

/-! A certificate using only optimized values. The deficit
also bounds the error relative to every minimizing row. -/
namespace V88.Marker
open Finset V88.TraceLoss
noncomputable section

variable {I Z : Type*} [Fintype I]

theorem deficit {f : Z → ℝ} {s : Z → I → ℝ} {u c : ℝ} {v : I → ℝ}
    (mass : ∀ p, ∑ i, s p i = c)
    (right : ∀ i, Minimum (fun p => f p+s p i) (v i))
    (p : Z) (atp : f p = u) :
    (∀ i, v i-u ≤ s p i) ∧
    (∑ i, |s p i-(v i-u)|) = c-(∑ i, (v i-u)) ∧
    ((∑ i, (v i-u)) = c ↔ ∀ i, v i-u = s p i) ∧ (∑ i, (v i-u)) ≤ c := by
  have le (i : I) : v i-u ≤ s p i := by
    have e : v i ≤ f p+s p i := (right i).1 p
    linarith only [e,atp]
  refine ⟨le,?_,?_,?_⟩
  · simp_rw [abs_of_nonneg (sub_nonneg.mpr (le _))]
    rw [sum_sub_distrib,mass]
  · rw [← mass p]
    exact sum_eq_sum_iff_of_le (fun i _ => le i) |>.trans
      ⟨fun h i => h i (mem_univ i),fun h i _ => h i⟩
  · exact (sum_le_sum (s := univ) (fun i _ => le i)).trans_eq (mass p)

variable [Fintype Z] [Nonempty I] [Nonempty Z] {L : ℕ}

theorem certificate {b : Z → ℝ} {s : Z → I → ℝ} {c : ℝ}
    {f : (I → Fin L) → ℝ} {g : (I → Fin L) → I → ℝ}
    (mass : ∀ p, ∑ i, s p i = c)
    (base : ∀ x, Minimum (fun p => line b s p x) (f x))
    (shift : ∀ x i, Minimum (fun p => line b s p x+s p i) (g x i))
    (big : Fintype.card Z*Fintype.card Z-Fintype.card Z < L) :
    (∃ x, ∑ i, (g x i-f x) = c) ∧
    ∀ x, (∑ i, (g x i-f x)) = c → ∃ p, ∀ i, g x i-f x = s p i := by
  constructor
  · obtain ⟨x,p,hp,h⟩ := grid b s big
    obtain ⟨q,hq⟩ := (base x).2
    have l := le_antisymm ((hp q).trans_eq hq) ((base x).1 p)
    refine ⟨x,(deficit mass (shift x) p l).2.2.1.mpr fun i => ?_⟩
    obtain ⟨r,hr⟩ := (shift x i).2
    have u := le_antisymm ((h i r).trans_eq hr) ((shift x i).1 p)
    linarith only [l,u]
  · intro x hx
    obtain ⟨p,hp⟩ := (base x).2
    exact ⟨p,(deficit mass (shift x) p hp).2.2.1.mp hx⟩

end
end V88.Marker
