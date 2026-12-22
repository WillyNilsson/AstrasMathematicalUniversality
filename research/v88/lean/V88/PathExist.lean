import V88.PathRead
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Set.Finite.Lattice

/-! Any two nonidentity involutions acting with finite coincidence
sets yield alternating lists of arbitrary length. Repetitions within
one list are allowed. The two lists have disjoint support. -/
namespace V88.View
variable {G X Y : Type*} [Group G]

theorem parity {p q : G} (hp : p*p=1) (hq : q*q=1)
    (pn : p ≠ 1) (qn : q ≠ 1) (i j : ℕ) :
    (q*p)^i ≠ p*(q*p)^j := by
  let a := q*p
  have commute (n : ℕ) : a^n*a = a*a^n := (pow_succ a n).symm.trans (pow_succ' a n)
  intro eq
  change a^i = p*a^j at eq
  have h : p*a = a*p := by
    apply mul_right_cancel (b := a^j)
    calc
      _ = p*a^j*a := by rw [mul_assoc,← commute,mul_assoc]
      _ = a*p*a^j := by rw [← eq,commute i,eq,← mul_assoc a p (a^j)]
  have inv : a*a=1 := by
    have e : a*p=q := by simp [a,mul_assoc,hp]
    calc
      _ = (q*p)*a := rfl
      _ = q*(p*a) := mul_assoc _ _ _
      _ = 1 := by rw [h,e,hq]
  have alt (n : ℕ) : a^n=1 ∨ a^n=a := by
    induction n with
    | zero => exact Or.inl (pow_zero a)
    | succ n ih =>
      rw [pow_succ]
      rcases ih with v|v
      · right; rw [v,one_mul]
      left; rw [v,inv]
  have pa : p ≠ a := by
    intro w
    exact qn (mul_right_cancel (b := p) (by rw [one_mul]; exact w.symm))
  rcases alt i with l|l <;> rcases alt j with r|r <;> rw [l,r] at eq
  · exact pn (by simpa using eq.symm)
  · exact pa (mul_right_cancel (b := a) (eq.symm.trans inv.symm))
  · exact pa (by simpa using eq.symm)
  exact pn (mul_right_cancel (b := a) (by simpa using eq.symm))

theorem alternating [MulAction G X] [Infinite X]
    (rare : ∀ a b : G, a ≠ b → {x : X | a • x = b • x}.Finite)
    {p q : G} (hp : p*p=1) (hq : q*q=1) (pn : p ≠ 1) (qn : q ≠ 1)
    (f g : X → Y) (F : ∀ t, f (p • t) = f t) (H : ∀ t, g (q • t) = g t)
    (n : ℕ) :
    ∃ x y : ℕ → X, (∀ i < n, ∀ j < n, x i ≠ y j) ∧
      (∀ j < n, f (x j) = f (y j)) ∧ (∀ j < n, g (y j) = g (x (j+1))) := by
  let B (i j : Fin n) : Set X :=
    {t | (q*p)^i.val • t = (p*(q*p)^j.val) • t}
  have fin : (⋃ i : Fin n, ⋃ j : Fin n, B i j).Finite :=
    Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
      rare _ _ (parity hp hq pn qn i.val j.val)
  obtain ⟨t,nt⟩ := fin.exists_notMem
  let x (i : ℕ) := (q*p)^i • t
  refine ⟨x,fun j => p • x j,?_,fun j _ => (F _).symm,?_⟩
  · intro i hi j hj e
    apply nt
    apply Set.mem_iUnion.mpr
    refine ⟨⟨i,hi⟩,Set.mem_iUnion.mpr ⟨⟨j,hj⟩,?_⟩⟩
    change (q*p)^i • t = (p*(q*p)^j) • t
    rw [mul_smul]
    exact e
  intro j _
  simp only [x,pow_succ',mul_smul,H]

end V88.View
