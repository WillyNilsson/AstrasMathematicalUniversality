import V88.AscentRow

/-! Any proper ideal with a sufficiently large first nonzero house
gives the same implication for short integral rows. Denominator
clearing is performed only after imposing both errors. -/
namespace V88.Ascent
open Finset NumberField
open scoped NumberField.House
noncomputable section

variable {X L : Type} [Fintype X] [Field L] [NumberField L]

def readK (h : X → 𝓞 L) (a : X → L) := ∑ x, (h x:L) * a x

theorem size_read {h : X → 𝓞 L} {a : X → L} {B M : ℝ} (hb : 0 ≤ B)
    (hh : ∀ i, ‖h i‖ ≤ B) (ha : ∀ i, house (a i) ≤ M) :
    house (readK h a) ≤ Fintype.card X * (B*M) := by
  apply (house_sum_le_sum_house ..).trans
  refine (sum_le_sum (g := fun _ => B*M) ?_).trans (by simp)
  intro x _
  exact (house_mul_le ..).trans (mul_le_mul (hh x) (ha x) (house_nonneg _) hb)

omit [NumberField L] in
theorem read_cast (h u : X → 𝓞 L) : ((h ⬝ᵥ u : 𝓞 L) : L) =
    readK h (fun x => (u x : L)) := by
  simp [dotProduct,readK,RingOfIntegers.coe_eq_algebraMap]

omit [NumberField L] in
theorem cancel {h u D G : X → 𝓞 L} {E : X → L} {c : L} (ne : c ≠ 0)
    (eq : ∀ x, (u x:L) = c*((D x:L)-G x-E x)) (kill : h ⬝ᵥ u = 0) :
    ((h ⬝ᵥ D - h ⬝ᵥ G : 𝓞 L) : L) = readK h E := by
  have t : readK h (fun x => (u x : L)) = 0 := by rw [← read_cast,kill]; simp
  change ((h ⬝ᵥ D:𝓞 L) : L) - ((h ⬝ᵥ G:𝓞 L) : L) = _
  rw [read_cast,read_cast]
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ ne
  rw [mul_zero]
  rw [← t]
  simp only [readK, ← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun x _ => by rw [eq]; ring

theorem ideal {B ε : ℝ} (hb : 0 ≤ B) {J : Ideal (𝓞 L)}
    (gap : ∀ z ∈ J, z ≠ 0 → Fintype.card X * (B*1) < ‖z‖)
    (tiny : Fintype.card X * (B*ε) < 1)
    {u D G : X → 𝓞 L} {E : X → L} {c : L} (ne : c ≠ 0)
    (eq : ∀ x, (u x:L) = c*((D x:L)-G x-E x))
    (goal : ∀ x, ‖D x‖ ≤ 1) (high : ∀ x, G x ∈ J)
    (low : ∀ x, house (E x) ≤ ε) : sees B u D := by
  intro h hh kill
  have same : h ⬝ᵥ D - h ⬝ᵥ G = 0 := by
    by_contra bad
    have low₁ : 1 ≤ house ((h ⬝ᵥ D - h ⬝ᵥ G : 𝓞 L) : L) :=
      one_le_house_of_isIntegral (h ⬝ᵥ D - h ⬝ᵥ G).isIntegral_coe
        (by intro h0; exact bad (RingOfIntegers.ext (by rw [h0]; rfl)))
    rw [cancel ne eq kill] at low₁
    exact tiny.not_ge (low₁.trans (size_read hb hh low))
  by_contra bad
  have mem : h ⬝ᵥ D ∈ J := by
    rw [sub_eq_zero.mp same]
    exact J.sum_mem fun x _ => J.mul_mem_left _ (high x)
  apply (gap _ mem bad).not_ge
  rw [House.norm_eq_house,read_cast]
  exact size_read hb hh goal

end
end V88.Ascent
