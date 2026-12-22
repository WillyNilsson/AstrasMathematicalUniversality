import V88.MoveLine

/-! Multiply finite lists of displacements, retaining every earlier
uniform bound. Only the displacements have to commute. -/
namespace V88.Move
open Finset
noncomputable section

structure Sample (G : Type*) where
  I : Type
  fin : Fintype I
  ne : Nonempty I
  disp : I → G

attribute [instance] Sample.fin Sample.ne

variable {G X : Type*} [AddCommMonoid G] [AddAction G X]

def Sample.good (p : Sample G) (f : X → ℝ) (ε : ℝ) :=
  ∀ x : X, ∑ i, f (p.disp i +ᵥ x) ≤ Fintype.card p.I*ε

def Sample.plus (p q : Sample G) : Sample G where
  I := p.I × q.I
  fin := inferInstance
  ne := inferInstance
  disp i := p.disp i.1 + q.disp i.2

variable {f : X → ℝ} {e : ℝ}

theorem Sample.formula (p q : Sample G) (f : X → ℝ) (e : ℝ) :
    (p.plus q).good f e ↔ ∀ x : X,
      ∑ i, ∑ j, f ((p.disp i + q.disp j) +ᵥ x) ≤
      (Fintype.card p.I:ℝ)*Fintype.card q.I*e := by
  change (∀ x : X, ∑ i : p.I × q.I, f ((p.disp i.1 + q.disp i.2) +ᵥ x) ≤
     (Fintype.card (p.I × q.I):ℝ)*e) ↔ _
  simp only [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]

theorem Sample.left (p q : Sample G) (hp : p.good f e) :
    (p.plus q).good f e := by
  rw [formula]
  intro x
  rw [sum_comm]
  simp only [add_vadd]
  refine le_trans (sum_le_sum (s := univ) (fun j _ => hp (q.disp j +ᵥ x))) ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem Sample.right (p q : Sample G) (hq : q.good f e) :
    (p.plus q).good f e := by
  rw [formula]
  intro x
  simp_rw [add_comm (p.disp _) (q.disp _),add_vadd]
  refine le_trans (sum_le_sum (s := univ) (fun i _ => hq (p.disp i +ᵥ x))) ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

variable [TopologicalSpace X] [CompactSpace X] [ContinuousConstVAdd G X]

theorem one (g : G) (nn : ∀ x, 0 ≤ f x) (fc : Continuous f) (test : Cheap g f)
    (he : 0 < e) : ∃ p : Sample G, p.good f e := by
  obtain ⟨N,h⟩ := uniform nn fc test he
  let p : Sample G := ⟨Fin (N+1),inferInstance,inferInstance,fun i => (i:ℕ) • g⟩
  refine ⟨p,fun x => ?_⟩
  have a := h (N+1) (by omega) x
  unfold line at a
  rw [← Fin.sum_univ_eq_sum_range] at a
  change ∑ i : Fin (N+1), f (((i:ℕ) • g) +ᵥ x) ≤ (Fintype.card (Fin (N+1)):ℝ)*e
  rwa [Fintype.card_fin]

theorem together {I : Type*} (f : I → X → ℝ)
    (nn : ∀ i x, 0 ≤ f i x) (fc : ∀ i, Continuous (f i))
    (test : ∀ i, ∃ g : G, Cheap g (f i)) (he : 0 < e)
    (s : Finset I) : ∃ p : Sample G, ∀ i ∈ s, p.good (f i) e := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨Unit,inferInstance,inferInstance,fun _ => 0⟩,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨g,hg⟩ := test i
    obtain ⟨p,hp⟩ := one g (nn i) (fc i) hg he
    obtain ⟨q,hq⟩ := ih
    refine ⟨p.plus q,fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|a
    · exact p.left q hp
    · exact p.right q (hq j a)

end
end V88.Move
