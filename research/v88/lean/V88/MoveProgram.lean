import V88.MoveRead
import V88.MoveWire

/-! Convexity is required only in turning separate integer product
bounds into a feasible starting point. The subsequent shift is joint. -/
namespace V88.Move
noncomputable section

variable {X J I G : Type*} [TopologicalSpace X] [CompactSpace X]

def products (u : J → X → ℝ) :=
  ∀ s : Finset J, ∀ k : s → ℕ, ∃ x : X, 0 ≤ ∑ j : s, (k j:ℝ)*u j x

theorem feasible (u : J → X → ℝ) (uc : ∀ j, Continuous (u j))
    (conv : ∀ s : Finset J, Convex ℝ (Set.range (fun x : X => fun j : s => u j x)))
    (test : products u) :
    ∃ x, ∀ j, 0 ≤ u j x := by
  let T (j : J) := {x : X | 0 ≤ u j x}
  have closed (j) : IsClosed (T j) := isClosed_le continuous_const (uc j)
  have finite (s : Finset J) : (Set.univ ∩ ⋂ j ∈ s, T j).Nonempty := by
    let W (x : X) (j : s) := u j x
    have wc : Continuous W := continuous_pi fun j => uc j
    have good (k : s → ℕ) : ∃ t ∈ Set.range W, 0 ≤ ∑ j : s, (k j:ℝ)*t j := by
      obtain ⟨x,h⟩ := test s k
      exact ⟨W x,Set.mem_range_self x,h⟩
    obtain ⟨_,⟨x,rfl⟩,h⟩ := Selection.orthant (conv s) (isCompact_range wc) good
    exact ⟨x,Set.mem_univ _,Set.mem_iInter.mpr fun j =>
      Set.mem_iInter.mpr fun hj => h ⟨j,hj⟩⟩
  obtain ⟨x,_,a⟩ := isCompact_univ.inter_iInter_nonempty _ closed finite
  exact ⟨x,fun j => Set.mem_iInter.mp a j⟩

variable [AddCommMonoid G] [AddAction G X] [ContinuousConstVAdd G X]

theorem normalize (S : Set X) (cl : IsClosed S)
    (stable : ∀ g : G, ∀ x ∈ S, g +ᵥ x ∈ S)
    (f : I → X → ℝ) (nn : ∀ i x, 0 ≤ f i x) (fc : ∀ i, Continuous (f i))
    (test : ∀ i, ∃ g : G, ∀ e : ℝ, 0 < e → ∀ x ∈ S,
      ∃ n : ℕ, line g (f i) n x < n*e)
    (x : X) (hx : x ∈ S) :
    ∃ y ∈ S, (∀ i, f i y = 0) ∧ y ∈ closure (Set.range fun g : G => g +ᵥ x) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp cl.isCompact
  let : AddAction G S := {
    vadd := fun g x => ⟨g +ᵥ (x:X),stable g _ x.property⟩
    add_vadd := fun g h x => Subtype.ext (add_vadd g h (x:X))
    zero_vadd := fun x => Subtype.ext (zero_vadd G (x:X)) }
  let : ContinuousConstVAdd G S := ⟨fun g =>
    ((continuous_const_vadd g).comp continuous_subtype_val).subtype_mk
      (fun x => stable g _ x.property)⟩
  let u (i : I) (y : S) := f i y
  have cheap (i : I) : ∃ g : G, Cheap g (u i) := by
    obtain ⟨g,hg⟩ := test i
    exact ⟨g,fun e he y => hg e he y y.property⟩
  obtain ⟨P,hP,a⟩ := simultaneous u (fun i y => nn i y)
      (fun i => (fc i).comp continuous_subtype_val) cheap
  let z : S := ⟨x,hx⟩
  have closed : IsClosed ((fun y : S => (y:X)) ⁻¹'
      closure (Set.range fun g : G => g +ᵥ x)) :=
    isClosed_closure.preimage continuous_subtype_val
  exact ⟨P z,(P z).property,fun i => a i z,
    Limit.point hP closed z (fun g => subset_closure (Set.mem_range_self g))⟩

theorem same_estimates (u : J → X → ℝ) (uc : ∀ j, Continuous (u j))
    (conv : ∀ s : Finset J, Convex ℝ (Set.range (fun x : X => fun j : s => u j x)))
    (stable : ∀ g : G, ∀ x, (∀ j, 0 ≤ u j x) → ∀ j, 0 ≤ u j (g +ᵥ x))
    (f : I → X → ℝ) (nn : ∀ i x, 0 ≤ f i x) (fc : ∀ i, Continuous (f i))
    (test : ∀ i, ∃ g : G, ∀ e : ℝ, 0 < e → ∀ x, (∀ j, 0 ≤ u j x) →
      ∃ n : ℕ, line g (f i) n x < n*e) :
    products u ↔ ∃ x, (∀ j, 0 ≤ u j x) ∧ ∀ i, f i x = 0 := by
  constructor
  · intro p
    obtain ⟨x,hx⟩ := feasible u uc conv p
    let S := {y : X | ∀ j, 0 ≤ u j y}
    have closed : IsClosed S := by
      have eq : S = ⋂ j, {y : X | 0 ≤ u j y} := by ext; simp [S]
      rw [eq]
      exact isClosed_iInter fun j => isClosed_le continuous_const (uc j)
    obtain ⟨y,h,a,_⟩ := normalize S closed stable f nn fc test x hx
    exact ⟨y,h,a⟩
  · rintro ⟨x,hx,_⟩ s k
    exact ⟨x,Finset.sum_nonneg fun j _ =>
      mul_nonneg (Nat.cast_nonneg _) (hx _)⟩

end
end V88.Move
