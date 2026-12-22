import V88.TraceTail

/-! A cost margin forces all minimizers into one prescribed
class and lets their other costs be compared there. -/
namespace V88.Marker
open V88.TraceLoss
noncomputable section

variable {Ω : Type*}

theorem force {b s : Ω → ℝ} {a c k ε : ℝ} (pos : 0 ≤ k)
    (low : ∀ p, 0 ≤ b p)
    (sep : ∀ p, s p = a ∨ a+ε ≤ s p)
    (witness : ∃ q, s q = a ∧ b q < k*ε)
    (best : Minimum (fun p => b p+k*s p) c) :
    ∀ p, b p+k*s p = c → s p = a ∧ ∀ x, s x = a → b p ≤ b x := by
  obtain ⟨q,hq,small⟩ := witness
  intro p hp
  have le (x : Ω) (hx : s x = a) : b p+k*s p ≤ b x+k*a := by
    rw [hp,← hx]
    exact best.1 x
  have sp : s p = a := by
    rcases sep p with h|h
    · exact h
    · have r := mul_le_mul_of_nonneg_left h pos
      linarith only [r,small,le q hq,low p]
  refine ⟨sp,fun x hx => ?_⟩
  have h := le x hx
  rwa [sp,add_le_add_iff_right] at h

theorem read {b s t : Ω → ℝ} {a u v k x : ℝ}
    (val : ∀ p, s p = a → t p = x)
    (old : Minimum (fun p => b p+k*s p) u)
    (new : Minimum (fun p => b p+t p+k*s p) v)
    (left : ∀ p, b p+k*s p = u → s p = a)
    (right : ∀ p, b p+t p+k*s p = v → s p = a) :
    v-u = x := by
  obtain ⟨p,hp⟩ := old.2
  obtain ⟨q,hq⟩ := new.2
  have l := old.1 q
  have r := new.1 p
  dsimp at hp hq l r
  linarith only [hp,hq,l,r,val p (left p hp),val q (right q hq)]

end
end V88.Marker
