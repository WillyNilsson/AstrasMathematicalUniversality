import V88.MoveMany

/-! The pointwise limit preserves all closed joint restrictions
stable under simultaneous displacement, including nonconvex ones. -/
namespace V88.Move
noncomputable section

variable {G X I : Type*} [AddCommMonoid G] [AddAction G X]
    [TopologicalSpace X]

def Limit (G : Type*) [AddCommMonoid G] [AddAction G X] (P : X → X) :=
  P ∈ closure (Set.range fun g : G => fun x : X => g +ᵥ x)

variable {P : X → X}

theorem Limit.keep (h : Limit G P) {J : Type*} {R : Set (J → X)}
    (closed : IsClosed R) (x : J → X)
    (allowed : ∀ g : G, (fun j => g +ᵥ x j) ∈ R) :
    (fun j => P (x j)) ∈ R := by
  let eval (F : X → X) := fun j => F (x j)
  have hc : Continuous eval := continuous_pi fun _ => continuous_apply _
  have sub : Set.range (fun g : G => fun x : X => g +ᵥ x) ⊆ eval ⁻¹' R := by
    rintro _ ⟨g,rfl⟩
    exact allowed g
  exact closure_minimal sub (closed.preimage hc) h

theorem Limit.point (h : Limit G P) {R : Set X} (closed : IsClosed R) (x : X)
    (allowed : ∀ g : G, g +ᵥ x ∈ R) : P x ∈ R := by
  have sub : Set.range (fun g : G => fun x : X => g +ᵥ x) ⊆ (fun F => F x) ⁻¹' R := by
    rintro _ ⟨g,rfl⟩
    exact allowed g
  exact closure_minimal sub (closed.preimage (continuous_apply x)) h

variable [T2Space X]

theorem Limit.fixed (h : Limit G P) (x : X) (hx : ∀ g : G, g +ᵥ x = x) : P x = x :=
  h.point (R := {x}) isClosed_singleton x hx

variable [ContinuousConstVAdd G X]

theorem Limit.comm (h : Limit G P) (g : G) (x : X) : P (g +ᵥ x) = g +ᵥ P x := by
  have closed : IsClosed {F : X → X | F (g +ᵥ x) = g +ᵥ F x} :=
    isClosed_eq (continuous_apply _) ((continuous_const_vadd g).comp (continuous_apply x))
  refine closure_minimal (s := Set.range fun g : G => fun x : X => g +ᵥ x) ?_ closed h
  rintro _ ⟨t,rfl⟩
  change t +ᵥ g +ᵥ x = g +ᵥ t +ᵥ x
  rw [← add_vadd,add_comm,add_vadd]

variable [CompactSpace X]

theorem retract (f : I → X → ℝ)
    (nn : ∀ i x, 0 ≤ f i x) (fc : ∀ i, Continuous (f i))
    (test : ∀ i, ∃ g : G, Cheap g (f i))
    (exact_fixed : ∀ x, (∀ i, f i x = 0) → ∀ g : G, g +ᵥ x = x) :
    ∃ P : X → X, Limit G P ∧
      (∀ i x, f i (P x) = 0) ∧ (∀ x, (∀ i, f i x = 0) → P x = x) ∧
      (∀ x, P (P x) = P x) ∧ (∀ g : G, ∀ x, P (g +ᵥ x) = P x) := by
  obtain ⟨P,hp,v⟩ := simultaneous f nn fc test
  have u : Limit G P := hp
  exact ⟨P,u,v,fun x h => u.fixed x (exact_fixed x h),
    fun x => u.fixed _ (exact_fixed _ (fun i => v i x)),
    fun g x => (u.comm g x).trans (exact_fixed _ (fun i => v i x) g)⟩

end
end V88.Move
