import V88.LocalPhase

/-! No matrix is an input to these conclusions. The finite code may be
non-free over Z/mZ. -/

namespace V88.Hyperbolic

variable {V W E I : Type} [AddCommGroup V] [AddCommGroup W]
  [AddCommGroup E] [Fintype I] {D : I → Type} [∀ i, AddCommGroup (D i)]
  [Finite V] [∀ i, Finite (D i)] [DivisibleBy E ℤ]

theorem nine {m : ℕ} [NeZero m] [Module (ZMod m) V] [Module (ZMod m) W]
    [∀ i, Module (ZMod m) (D i)] (r : ∀ i, V →ₗ[ZMod m] D i)
    (hr : ∀ x y, (∀ i, r i x = r i y) → x = y)
    (Q : V → E) (f : W →+ E) (B : V →ₗ[ZMod m] V →ₗ[ZMod m] W)
    (q : ∀ a b, Q (a+b) = Q a + Q b + f (B a b))
    (symm : ∀ a b, B a b = B b a) :
    Local r Q f B (Fin 4) := by
  obtain ⟨A,h⟩ := four m
  exact realize r hr Q f B q symm A h

theorem three [Module (ZMod 2) V] [Module (ZMod 2) W]
    [∀ i, Module (ZMod 2) (D i)] (r : ∀ i, V →ₗ[ZMod 2] D i)
    (hr : ∀ x y, (∀ i, r i x = r i y) → x = y)
    (Q : V → E) (f : W →+ E) (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] W)
    (q : ∀ a b, Q (a+b) = Q a + Q b + f (B a b))
    (symm : ∀ a b, B a b = B b a) :
    Local r Q f B (Fin 1) :=
  realize r hr Q f B q symm 1 binary

end V88.Hyperbolic
