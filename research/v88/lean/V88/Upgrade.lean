import V88.Saturation

/-! A simultaneous improvement criterion. The first monoid indexes arbitrary
input arrays, the second the tests to be pinned to their upper bounds.
The optimizer of each mixed product may be a different point. -/

namespace V88.Selection

variable {T C X : Type*} [Monoid T] [Monoid C] [TopologicalSpace X]
  {K : Set X}

/-- A mixed envelope bound with one auxiliary test on each side suffices
to dominate every old score and attain every cap in a single choice. -/
theorem upgrade (hk : IsCompact K) (code : C →* T)
    (out : T → X → ℝ) (base : T → ℝ) (cap : C → ℝ) (env : T → ℝ)
    (co : ∀ t, Continuous (out t))
    (ot : ∀ a b x, out (a*b) x = out a x + out b x)
    (bt : ∀ a b, base (a*b) = base a + base b)
    (cc : ∀ a b, cap (a*b) = cap a + cap b)
    (bound : ∀ c x, x ∈ K → out (code c) x ≤ cap c)
    (mix : ∀ x ∈ K, ∀ y ∈ K, ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r+s=1 →
      ∃ z ∈ K, ∀ t, out t z = r * out t x + s * out t y)
    (att : ∀ t, ∃ x ∈ K, env t ≤ out t x)
    (test : ∀ t c, base t + cap c ≤ env (t * code c)) :
    ∃ x ∈ K, (∀ t, base t ≤ out t x) ∧ (∀ c, out (code c) x = cap c) := by
  let A (p : T × C) (_ : Finset Unit) (x : X) :=
    out (p.1 * code p.2) x - (base p.1 + cap p.2)
  have add (a b : T × C) (J : Finset Unit) (x : X) :
      A (a*b) J x = A a J x + A b J x := by
    simp only [A, Prod.fst_mul, Prod.snd_mul, ot, bt, cc, map_mul]
    ring
  have hc : ∀ p J, Continuous (A p J) :=
    fun p _ => (co (p.1 * code p.2)).sub continuous_const
  have hm : ∀ p x, x ∈ K → Antitone (fun J => A p J x) :=
    fun _ _ _ _ _ _ => le_rfl
  have mx : ∀ x ∈ K, ∀ y ∈ K, ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r+s=1 →
      ∃ z ∈ K, ∀ p J, A p J z = r * A p J x + s * A p J y := by
    intro x hx y hy r s hr hs h
    obtain ⟨z,hz,hz'⟩ := mix x hx y hy r s hr hs h
    refine ⟨z,hz,fun p J => ?_⟩
    simp only [A, hz']
    linear_combination (base p.1 + cap p.2) * h
  have one (p : T × C) : ∃ x ∈ K, 0 ≤ A p ∅ x := by
    obtain ⟨x,hx,h⟩ := att (p.1 * code p.2)
    exact ⟨x,hx,sub_nonneg.mpr ((test p.1 p.2).trans h)⟩
  have ok := (threshold_iff A add hk hc hm mx 1 0).mpr (by
    intro m p J
    rw [mul_zero]
    exact one (1^m*p))
  obtain ⟨x,hx,good,_⟩ := ok
  have bz : base 1 = 0 := by simpa using (bt 1 1).symm
  have cz : cap 1 = 0 := by simpa using (cc 1 1).symm
  refine ⟨x,hx,fun t => ?_,fun c => le_antisymm (bound c x hx) ?_⟩
  · simpa [A, cz] using good (t,1) ∅
  · simpa [A, bz] using good (1,c) ∅

end V88.Selection
