import V88.LowerShift
import Lib.Topology.CompactMinimal

/-! Compact minimal selection with one prescribed value.
Once addition against the prescribed factor is forced, all other
factor shifts preserve that value. -/
namespace V88.Lower
open Set Filter Topology
noncomputable section

variable {M : Type*} [CommMonoid M] {R : Rule M} {C : ℝ} {p H : M → ℝ}

theorem rooted_closed (R : Rule M) (C : ℝ) :
    IsClosed {g : M → ℝ | Rooted R C g} := by
  have eq : {g : M → ℝ | Rooted R C g} =
      {g | (∀ x, 0 ≤ g x) ∧ g 1 = 0 ∧
        (∀ x y, g (x*y) ≤ g x + g y) ∧
        (∀ x y, g (R.join x y) ≤ max (g x) (g y) + C) ∧
        (∀ x y, ∀ _ : R.rel x y, g x ≤ g y) ∧
        (∀ (x : M) (n : ℕ), g (x^n) = (n : ℝ)*g x)} := by
    ext g
    constructor
    · intro h
      exact ⟨h.nn, h.unit, h.sub, h.fork, fun _ _ => h.mono, h.power⟩
    · rintro ⟨a,b,c,d,e,t⟩
      exact ⟨⟨⟨a,b,c,d⟩,fun {_ _} => e _ _⟩,t⟩
  rw [eq]
  simp only [ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply _))
    (IsClosed.inter (isClosed_eq (continuous_apply _) continuous_const)
      (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))))
  · exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply _) (by fun_prop)
  · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (continuous_apply _)
      (by fun_prop)
  · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply _) (continuous_apply _)
  · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (continuous_apply _)
      (by fun_prop)

/-- The selected function agrees at D. It may fall elsewhere. -/
theorem select (h : Rooted R C p) (D : M) :
    ∃ g, Rooted R C g ∧ g ≤ p ∧ g D = p D ∧ ∀ x y, g (x*y) = g x + g y := by
  let S := {g : M → ℝ | Rooted R C g ∧ g ≤ p ∧ g D = p D}
  have closed : IsClosed S := (rooted_closed R C).inter
    (isClosed_Iic.inter (isClosed_eq (continuous_apply D) continuous_const))
  have compact : IsCompact S :=
    (isCompact_Icc (a := (0 : M → ℝ)) (b := p)).of_isClosed_subset closed
      fun _ hh => ⟨hh.1.nn,hh.2.1⟩
  obtain ⟨g,le,⟨hg,_,pin⟩,mini⟩ := compact.exists_le_minimal (show p ∈ S from ⟨h,le_rfl,rfl⟩)
  have fixed (v : M) (hv : shift g v D = g D) : ∀ x, g (x*v) = g x + g v := by
    have low := hg.below v
    have eq := le_antisymm low (mini ⟨hg.shifted v,low.trans le,hv.trans pin⟩ low)
    intro x
    simpa only [eq] using hg.plus v x
  have anchor := fixed D (hg.keep D)
  exact ⟨g,hg,le,pin,fun x y => fixed y (hg.retain anchor y) x⟩

/-- The least per-copy cost is attained at a prescribed tensor, even if
the given bound fails monotonicity. -/
theorem attain (h : Bound R C H) (D : M) :
    ∃ g, Rooted R C g ∧ g ≤ H ∧ g D = h.weak.rate D ∧
      ∀ x y, g (x*y) = g x + g y := by
  obtain ⟨g,hg,le,pin,add⟩ := select h.weak.rooted D
  exact ⟨g,hg,fun x => ((le x).trans (h.weak.rate_le x)).trans (h.le (R.refl x)),pin,add⟩

/-- A single additive minorant agrees with H at D iff no power of D
can be supplied below the target price. No pointwise maximizing
function on the entire domain is postulated. -/
theorem criterion (h : Bound R C H) (D : M) :
    (∀ (n : ℕ) (y : M), R.rel (D^n) y → n * H D ≤ H y) ↔
      ∃ g, Rooted R C g ∧ g ≤ H ∧ g D = H D ∧ ∀ x y, g (x*y) = g x + g y := by
  constructor
  · intro test
    obtain ⟨p,hp,le,pin⟩ := start h D test
    obtain ⟨g,hg,l,d,a⟩ := select hp D
    exact ⟨g,hg,l.trans le,d.trans pin,a⟩
  · rintro ⟨g,hg,l,d,_⟩ n y r
    rw [← d, ← hg.power]
    exact (hg.mono r).trans (l _)

end
end V88.Lower
