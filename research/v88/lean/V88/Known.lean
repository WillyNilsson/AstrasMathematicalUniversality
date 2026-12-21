import V88.Format

/-! Scale by products of readable factors before passing to the field. -/

open Tensor TensorClass Partitions
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

noncomputable section

namespace V88.Format

variable {X S A : Type} [ValuedSeminormedRing A] (F : Functional A S) [Fintype X]

theorem restrict_size (L : Layout S X) (T : X → A) (Q : Finset S)
    (hQ : L.supp ⊆ Q) :
    size F L T = F.comap (Subtype.val : Q → S)
      (classOf (fun i : Q => part L i) T) := by
  rw [size_eq, ← Functional.apply_push_eq_comap, push_classOf_eq]
  have eq : Partitions.push (fun i : Q => part L i) Subtype.val = part L := by
    funext s
    ext x y
    rw [Partitions.push_apply]
    constructor
    · intro h
      by_cases hs : s ∈ L.supp
      · exact h ⟨s,hQ hs⟩ rfl
      exact L.rel_of_notMem hs x y
    · rintro h i rfl
      exact h
  apply congrArg F
  refine classOf_congr (Equiv.refl X) (fun _ => rfl) ?_
  intro v s t
  rw [eq]
  rfl

variable [Nonempty S] {I : Type} [Fintype I]

theorem products_le (L : Layout S X) (T : X → A) (v : I → S) (f g : I → X → A)
    (known : ∀ i, L.At (v i) (f i) ∧ L.At (v i) (g i))
    (small : ∀ x, abv A (∏ i, f i x) ≤ abv A (∏ i, g i x)) :
    size F L (fun x => (∏ i, f i x) * T x) ≤ size F L (fun x => (∏ i, g i x) * T x) := by
  classical
  let o := Classical.arbitrary S
  let Q : Finset S := insert o (L.finite_supp.toFinset ∪ Finset.univ.image v)
  let : Nonempty Q := ⟨⟨o, by simp [Q]⟩⟩
  have hQ : L.supp ⊆ Q := by intro s hs; simp [Q, hs]
  let w (i : I) : Q := ⟨v i, by simp [Q]⟩
  rw [restrict_size F _ _ Q hQ, restrict_size F _ _ Q hQ]
  exact Value.visible_le (RingHom.id A) (RingHom.id A) F F (fun _ => le_rfl)
    Subtype.val (fun i : Q => part L i) T w f g
    (fun i x y h => ⟨(known i).1 x y h, (known i).2 x y h⟩) small

/-- Only the combined coefficient must be small, even over a nonfield. -/
theorem scaled (L : Layout S X) (T : X → A) (v : I → S) (f : I → X → A)
    (c d : A) (known : ∀ i, L.At (v i) (f i))
    (small : ∀ x, abv A (c * ∏ i, f i x) ≤ abv A d) :
    size F L (fun x => (c * ∏ i, f i x) * T x) ≤ (abv A d : ℝ) * size F L T := by
  classical
  let w : Option I → S := fun i => Option.elim i (Classical.arbitrary S) v
  let a : Option I → X → A := fun i => Option.elim i (fun _ => c) f
  let b : Option I → X → A := fun i => Option.elim i (fun _ => d) (fun _ _ => 1)
  have read : ∀ i, L.At (w i) (a i) ∧ L.At (w i) (b i) := by
    rintro (_|i)
    · exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    exact ⟨known i, fun _ _ _ => rfl⟩
  have cmp := products_le F L T w a b read (by simpa [Fintype.prod_option, a,b] using small)
  rw [← smul_size]
  simpa [Fintype.prod_option, a,b, Pi.smul_def, smul_eq_mul] using cmp

end V88.Format
