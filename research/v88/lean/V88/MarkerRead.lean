import V88.MarkerSelect

/-! A perturbation whose cost is constant on one exposed class
can be read exactly by subtracting two optimized values. -/
namespace V88.Marker
open V88.TraceLoss
noncomputable section

variable {Ω : Type*}

theorem exact_shift {b s t : Ω → ℝ} {a u v k x ε : ℝ} (pos : 0 ≤ k)
    (low : ∀ p, 0 ≤ b p) (inc : ∀ p, 0 ≤ t p)
    (sep : ∀ p, s p = a ∨ a+ε ≤ s p)
    (val : ∀ p, s p = a → t p = x)
    (witness : ∃ q, s q = a ∧ b q+x < k*ε)
    (old : Minimum (fun p => b p+k*s p) u)
    (new : Minimum (fun p => b p+t p+k*s p) v) : v-u = x := by
  obtain ⟨q,hq,small⟩ := witness
  rw [← val q hq] at small
  have sm := (le_add_of_nonneg_right (a := b q) (inc q)).trans_lt small
  refine read val old new (fun p hp => ?_) (fun p hp => ?_)
  · exact (force pos low sep ⟨q,hq,sm⟩ old p hp).1
  · exact (force (b := fun p => b p+t p) pos (fun p => add_nonneg (low p) (inc p)) sep
      ⟨q,hq,small⟩ new p hp).1

theorem together {b s t : Ω → ℝ} {a c u v k ε δ : ℝ} (pos : 0 ≤ k)
    (low : ∀ p, 0 ≤ b p)
    (sep : ∀ p, s p = a ∨ a+ε ≤ s p) (sep' : ∀ p, t p = c ∨ c+δ ≤ t p)
    (ok : ∃ q, s q = a ∧ b q < k*ε) (ok' : ∃ q, t q = c ∧ b q < k*δ)
    (left : Minimum (fun p => b p+k*s p) u)
    (right : Minimum (fun p => b p+k*t p) v)
    (classes : ∀ p q, s p = a → t q = c → (s q = a ↔ t p = c)) :
    (∃ p, b p+k*s p = u ∧ b p+k*t p = v) ↔ ∃ p, s p = a ∧ t p = c := by
  have l := force pos low sep ok left
  have r := force pos low sep' ok' right
  constructor
  · rintro ⟨p,hp,hq⟩
    exact ⟨p,(l p hp).1,(r p hq).1⟩
  rintro ⟨z,hz,hz'⟩
  obtain ⟨p,hp⟩ := left.2
  obtain ⟨q,hq⟩ := right.2
  have lp := (l p hp).1
  have rq := (r q hq).1
  have tp := (classes p z lp hz').mp hz
  have sq := (classes z q hz rq).mpr hz'
  refine ⟨p,hp,le_antisymm ?_ (right.1 p)⟩
  rw [tp,← rq]
  exact ((add_le_add_left ((l p hp).2 q sq) _)).trans (le_of_eq hq)

end
end V88.Marker
