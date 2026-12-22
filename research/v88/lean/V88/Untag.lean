import V88.Tag
import V88.Known

/-!
For disjoint blocks in the OpenAI definition, all sites already know
the index on nonzero samples. Thus retaining a separate tag costs nothing.
-/

open Tensor TensorClass Partitions
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

noncomputable section

namespace V88.Format

open Finset
variable {X S I A : Type} [ValuedSeminormedRing A] (F : Functional A S)

/-- Uniform definition, including the empty support. -/
def rate (s : Finset S) := F.ghzRate (Subtype.val : s → S)

theorem rate_nonneg (s : Finset S) (hs : s.Nonempty) : 0 ≤ rate F s := by
  let : Nonempty s := hs.to_subtype
  exact F.ghzRate_nonneg _

theorem rate_one (v : S) : rate F {v} = 0 := by
  let : Nonempty (↑({v} : Finset S) : Type) := ⟨⟨v, by simp⟩⟩
  apply le_antisymm _ (rate_nonneg F _ (singleton_nonempty v))
  refine le_trans (b := F.dist v v) ?_ (F.dist_self v).le
  apply F.ghzRate_mono
  rintro _ ⟨⟨x,hx⟩, rfl⟩
  have eq : x = v := mem_singleton.mp hx
  exact ⟨0, eq.symm⟩

variable [Fintype X] [Fintype I]

theorem untag [Nonempty I] {s : Finset S} {L : Layout S X} (T : I → X → A)
    (hs : s.Nonempty) (blocks : IsBlock s L T) :
    Direct.tagSize F (Subtype.val : s → S) (fun v => part L v) T =
      F.comap (Subtype.val : s → S) (classOf (fun v : s => part L v) (∑ i, T i)) := by
  classical
  let κ : Partitions s X := fun v => part L v
  have label (x : X) : ∃ i, ∀ j, T j x ≠ 0 → i = j := by
    by_cases h : ∃ i, T i x ≠ 0
    · obtain ⟨i,hi⟩ := h
      obtain ⟨v,hv⟩ := hs
      exact ⟨i, fun j hj => blocks v hv i j x x (L.refl v x) hi hj⟩
    exact ⟨Classical.arbitrary I, fun j hj => (h ⟨j,hj⟩).elim⟩
  choose c hc using label
  let f (x : X) := (x,c x)
  have weight (x : X) : (∑ i, T i) x = Direct.tagged T (f x) := by
    rw [Finset.sum_apply, sum_eq_single_of_mem (c x) (mem_univ _)]
    · rfl
    intro i _ ne
    exact Classical.byContradiction fun h => ne (hc x i h).symm
  have support (z : X × I) (h : Direct.tagged T z ≠ 0) : z ∈ Set.range f :=
    ⟨z.1, Prod.ext rfl (hc _ _ h)⟩
  have known (v : s) (x y : X) (hx : (∑ i, T i) x ≠ 0) (hy : (∑ i, T i) y ≠ 0) :
      (κ.prod (⊥ : Partitions s I)) v (f x) (f y) ↔ κ v x y := by
    rw [weight] at hx hy
    exact ⟨And.left, fun h => ⟨h, blocks v v.property _ _ _ _ h hx hy⟩⟩
  have h := IsSimulatedBy.and_of_injective (f := f) (fun _ _ h => congrArg Prod.fst h)
    support weight known
  exact le_antisymm ((F.comap _).isAsympMonotone.monotone h.2.classOf_le)
    ((F.comap _).isAsympMonotone.monotone h.1.classOf_le)

theorem disjoint {s : Finset S} {L : Layout S X} (T : I → X → A)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (blocks : IsBlock s L T) :
    logBot (size F L (∑ i, T i)) = soft (rate F s) (fun i => logBot (size F L (T i))) := by
  cases isEmpty_or_nonempty I with
  | inl h => simp [zero_size]
  | inr h =>
    let : Nonempty s := hs.to_subtype
    simp_rw [restrict_size F L _ s hL]
    rw [← untag F T hs blocks]
    exact Direct.tag_soft ..

end V88.Format
