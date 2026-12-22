import V88.WeightRise
import Mathlib.Topology.Compactness.Compact

/-! Compactness at each finite threshold exchanges optimization
and passage to the large-distance limit. -/
namespace V88.Stable
open Set V88.Stable.Tree
noncomputable section

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]

def Achievable (g : Ω → ℝ → ℝ) (C : ℝ) :=
  ∀ r : ℝ, 0 < r → ∃ p, g p r ≤ C

theorem choose {g : Ω → ℝ → ℝ} (inc : ∀ p, Rising (g p))
    (cont : ∀ r : ℝ, 0 < r → Continuous (fun p => g p r)) (C : ℝ) :
    Achievable g C ↔ ∃ p, Below (g p) C := by
  constructor
  · intro test
    let Z (r : Set.Ioi (0:ℝ)) := {p | g p r.val ≤ C}
    have cls (r) : IsClosed (Z r) := isClosed_le (cont _ r.property) continuous_const
    have live (r) : (Z r).Nonempty := test r.val r.property
    have nest : Directed (fun A B => A ⊇ B) Z := by
      intro r s
      rcases le_total r.val s.val with l|l
      · exact ⟨s,fun p h => (inc p _ _ r.property l).trans h,Subset.rfl⟩
      exact ⟨r,Subset.rfl,fun p h => (inc p _ _ s.property l).trans h⟩
    have : Nonempty (Set.Ioi (0:ℝ)) := ⟨⟨1,by norm_num⟩⟩
    obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Z
      nest live (fun r => (cls r).isCompact) cls
    exact ⟨p,fun r h => mem_iInter.mp hp ⟨r,h⟩⟩
  · rintro ⟨p,h⟩ r hr
    exact ⟨p,h r hr⟩

end
end V88.Stable
