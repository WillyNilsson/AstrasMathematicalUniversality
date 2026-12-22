import V88.Quadratic
import V88.NaturalCopies
import V88.ExtendPhase
import V88.FourSquares

/-! Local reversible permutations and local phase corrections, acting
on a code specified by its jointly injective list of symbol maps. -/

namespace V88.Hyperbolic

open Matrix

variable {R J V W E I : Type} [CommRing R] [Fintype J] [LinearOrder J]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [AddCommGroup E] [Fintype I] {D : I → Type} [∀ i, AddCommGroup (D i)]
    [∀ i, Module R (D i)] (r : ∀ i, V →ₗ[R] D i)

def records : Copies J V →+ (∀ i, Copies J (D i)) :=
  AddMonoidHom.mk' (fun x i => read (r i) x) (fun x y => funext fun i => read_add (r i) x y)

omit [Fintype I] [Fintype J] [LinearOrder J] in
theorem faithful (hr : ∀ x y, (∀ i, r i x = r i y) → x = y) :
    Function.Injective (records (J := J) r) := by
  intro x y he
  have eq (i : I) : read (r i) x = read (r i) y := congrFun he i
  exact Prod.ext (hr _ _ (fun i => congrArg Prod.fst (eq i)))
    (Prod.ext (funext fun j => hr _ _ fun i =>
      congrFun (congrArg (fun t => t.2.1) (eq i)) j)
      (funext fun j => hr _ _ fun i =>
        congrFun (congrArg (fun t => t.2.2) (eq i)) j))

variable [Finite V] [∀ i, Finite (D i)] [DivisibleBy E ℤ]

def Local (Q : V → E) (f : W →+ E) (B : V →ₗ[R] V →ₗ[R] W) (J : Type)
    [Fintype J] : Prop :=
  ∃ (g : Copies J V ≃ Copies J V) (l : ∀ i, Copies J (D i) ≃ Copies J (D i))
      (c : ∀ i, Copies J (D i) →+ E),
    (∀ x i, read (r i) (g x) = l i (read (r i) x)) ∧
    ∀ x, copies Q (g x) = pairs Q f B x + ∑ i, c i (read (r i) x)

theorem realize (hr : ∀ x y, (∀ i, r i x = r i y) → x = y)
    (Q : V → E) (f : W →+ E) (B : V →ₗ[R] V →ₗ[R] W)
    (q : ∀ a b, Q (a+b) = Q a + Q b + f (B a b))
    (symm : ∀ a b, B a b = B b a)
    (A : Matrix J J R) (h : Aᵀ * A = -1) :
    Local r Q f B J := by
  obtain ⟨χ,hχ⟩ := difference Q f B q symm A h
  obtain ⟨c,hc⟩ := separate _ (faithful r hr) χ
  refine ⟨Equiv.ofBijective _ (reversible A h),
    fun _ => Equiv.ofBijective _ (reversible A h), c, fun x i => natural A (r i) x, ?_⟩
  intro x
  exact (hχ x).trans (congrArg (pairs Q f B x + ·) (hc x))

end V88.Hyperbolic
