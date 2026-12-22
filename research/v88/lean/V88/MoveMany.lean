import V88.MoveSample

/-! Any finite set of tests on any finite set of starting points
can simultaneously be made small by a single actual displacement. -/
namespace V88.Move
open Finset
noncomputable section

variable {G X I : Type*} [AddCommMonoid G] [AddAction G X]

def score (f : I → X → ℝ) (s : Finset (I × X)) (F : X → X) :=
  ∑ t ∈ s, f t.1 (F t.2)

theorem one_shift (f : I → X → ℝ) {s : Finset (I × X)}
    (p : Sample G) {e : ℝ} (h : ∀ t ∈ s, p.good (f t.1) e) :
    ∃ g : G, score f s (fun x => g +ᵥ x) ≤ s.card*e := by
  have b : (∑ i, score f s (fun x => p.disp i +ᵥ x)) ≤
      ∑ _ : p.I, (s.card:ℝ)*e := by
    unfold score
    rw [sum_comm]
    refine le_trans (sum_le_sum (s := s) (fun t ht => h t ht t.2)) ?_
    rw [sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
    exact le_of_eq (by ring)
  obtain ⟨i,_,v⟩ := exists_le_of_sum_le univ_nonempty b
  exact ⟨p.disp i,v⟩

variable [TopologicalSpace X] [CompactSpace X] [ContinuousConstVAdd G X]

theorem many (f : I → X → ℝ)
    (nn : ∀ i x, 0 ≤ f i x) (fc : ∀ i, Continuous (f i))
    (test : ∀ i, ∃ g : G, Cheap g (f i))
    (s : Finset (I × X)) {e : ℝ} (he : 0 < e) :
    ∃ g : G, score f s (fun x => g +ᵥ x) < e := by
  classical
  let d := e/(s.card+1:ℝ)
  have pd : 0 < d := by unfold d; positivity
  obtain ⟨p,hp⟩ := together f nn fc test pd (s.image Prod.fst)
  obtain ⟨g,b⟩ := one_shift (s := s) f p (fun t ht => hp _ (mem_image_of_mem _ ht))
  refine ⟨g,b.trans_lt ?_⟩
  have eq : ((s.card:ℝ)+1)*d = e := by
    unfold d
    field_simp
  linarith only [pd,eq]

theorem simultaneous (f : I → X → ℝ)
    (nn : ∀ i x, 0 ≤ f i x) (fc : ∀ i, Continuous (f i))
    (test : ∀ i, ∃ g : G, Cheap g (f i)) :
    ∃ P ∈ closure (Set.range fun g : G => fun x : X => g +ᵥ x),
      ∀ i x, f i (P x) = 0 := by
  let C := closure (Set.range fun g : G => fun x : X => g +ᵥ x)
  let T (t : I × X) := {P : X → X | f t.1 (P t.2) = 0}
  have closed (t : I × X) : IsClosed (T t) :=
    isClosed_eq ((fc _).comp (continuous_apply _)) continuous_const
  have c : IsCompact C := isClosed_closure.isCompact
  have hn : C.Nonempty := ⟨_,subset_closure (Set.mem_range_self (0:G))⟩
  have finite (s : Finset (I × X)) : (C ∩ ⋂ t ∈ s, T t).Nonempty := by
    have hs : Continuous (score f s) :=
      continuous_finsetSum _ (fun t _ => (fc t.1).comp (continuous_apply t.2))
    obtain ⟨P,hP,hb⟩ := c.exists_isMinOn hn hs.continuousOn
    have b : score f s P ≤ 0 := by
      by_contra! h
      obtain ⟨g,a⟩ := many f nn fc test s h
      exact a.not_ge (isMinOn_iff.mp hb _ (subset_closure (Set.mem_range_self g)))
    refine ⟨P,hP,Set.mem_iInter.mpr fun t => Set.mem_iInter.mpr fun ht => ?_⟩
    exact le_antisymm ((single_le_sum (f := fun u : I × X => f u.1 (P u.2))
      (fun _ _ => nn _ _) ht).trans b) (nn _ _)
  obtain ⟨P,hp,h⟩ := c.inter_iInter_nonempty T closed finite
  exact ⟨P,hp,fun i x => Set.mem_iInter.mp h (i,x)⟩

end
end V88.Move
