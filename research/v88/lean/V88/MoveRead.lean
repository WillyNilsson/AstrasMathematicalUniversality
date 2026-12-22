import V88.MovePenalty
import V88.MoveKeep

/-! A bound on normalized choices is equivalent to a bound, with
arbitrarily small slack, on one finite average over displacements. -/
namespace V88.Move
open Finset
noncomputable section

variable {G X I : Type*} [AddCommMonoid G] [AddAction G X]

theorem Sample.paid (p : Sample G) {s : Finset I} {f : I → X → ℝ}
    {e b C : ℝ} (hc : 0 ≤ C) (h : ∀ i ∈ s, p.good (f i) e)
    {u : X → ℝ} (estimate : ∀ x, u x ≤ b+C*∑ i ∈ s, f i x) :
    p.good u (b+C*s.card*e) := by
  intro x
  apply le_trans (sum_le_sum (s := univ) (fun j _ => estimate (p.disp j +ᵥ x)))
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_comm]
  have v := sum_le_sum (s := s) (fun i hi => h i hi x)
  rw [sum_const,nsmul_eq_mul] at v
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left v hc) _)
    (le_of_eq (by ring))

variable [TopologicalSpace X] [CompactSpace X] [ContinuousConstVAdd G X]

theorem averages (f : I → X → ℝ)
    (nn : ∀ i x, 0 ≤ f i x) (fc : ∀ i, Continuous (f i))
    (test : ∀ i, ∃ g : G, Cheap g (f i))
    (exact_fixed : ∀ x, (∀ i, f i x = 0) → ∀ g : G, g +ᵥ x = x)
    {u : X → ℝ} (uc : Continuous u) (b : ℝ) :
    (∀ x, (∀ i, f i x = 0) → u x ≤ b) ↔
      ∀ ε : ℝ, 0 < ε → ∃ p : Sample G, p.good u (b+ε) := by
  constructor
  · intro a ε hε
    obtain ⟨s,C,p,h⟩ := penalty f nn fc uc (b := b+ε/2)
      (fun x z => (a x z).trans_lt (lt_add_of_pos_right _ (half_pos hε)))
    let e := ε/2/(C*s.card+1)
    have pos : 0 < e := by unfold e; positivity
    obtain ⟨d,v⟩ := together f nn fc test pos s
    have eq : (C*s.card+1)*e = ε/2 := by unfold e; field_simp
    refine ⟨d,fun x => (d.paid p v h x).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (by linarith only [pos,eq]) (by positivity)
  · intro a x z
    by_contra! h
    obtain ⟨d,v⟩ := a _ (half_pos (sub_pos.mpr h))
    have w := v x
    simp only [exact_fixed x z,sum_const,card_univ,nsmul_eq_mul] at w
    have p : (0:ℝ) < Fintype.card d.I := by exact_mod_cast Fintype.card_pos
    linarith only [h,le_of_mul_le_mul_left w p]

variable [T2Space X]

theorem all_moves (f : I → X → ℝ)
    (nn : ∀ i x, 0 ≤ f i x) (fc : ∀ i, Continuous (f i))
    (test : ∀ i, ∃ g : G, Cheap g (f i))
    (exact_fixed : ∀ x, (∀ i, f i x = 0) → ∀ g : G, g +ᵥ x = x)
    {u : X → ℝ} (uc : Continuous u) (b : ℝ) :
    (∃ x, (∀ i, f i x = 0) ∧ b ≤ u x) ↔
      ∃ x, ∀ g : G, b ≤ u (g +ᵥ x) := by
  constructor
  · rintro ⟨x,hx,p⟩
    exact ⟨x,fun g => by rwa [exact_fixed x hx g]⟩
  · rintro ⟨x,hx⟩
    obtain ⟨P,hP,p,_⟩ := retract f nn fc test exact_fixed
    exact ⟨P x,fun i => p _ _,hP.point (isClosed_le continuous_const uc) x hx⟩

end
end V88.Move
