import V88.QuadPaid
import V88.QuadDetect

/-! Uniformity on every target log alphabet t and every permitted
log-height A. Neither the saving nor the power in the detecting
radius depends on the chosen point of the interval. -/
namespace V88.GridPrice
open Real NumberField Ascent
open scoped NumberField.House
noncomputable section

def size (k L : ℕ) (u : ℝ) : ℝ := 2^k*L*u
def cells (k L : ℕ) : ℝ := ((2:ℝ)^k)^2*L

theorem window {u H x D s τ δ : ℝ} (pu : 0 < u) (ph : 0 < H) (_ps : 0 < τ)
    (stress : x*u < D*s) (discount : 0 < δ) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ t A : ℝ, 0 < t → C*t ≤ A → A ≤ t^2 →
      ∃ k L : ℕ, 1 ≤ L ∧ t ≤ size k L u ∧ size k L u ≤ 2*t ∧
        x*L*u+104*log (L+1:ℝ) ≤ D*s*L ∧
        (4-δ)*size k L u ≤ (4-δ/2)*t ∧ H*cells k L ≤ A ∧
        α*A ≤ cells k L ∧ 12/(τ*α)*t ≤ A := by
  obtain ⟨J,pj,fee,cost⟩ := threshold stress discount
  obtain ⟨α,C,pa,pc,e⟩ := scales pu ph J pj
  refine ⟨α,max C (12/(τ*α)),pa,pc.trans_le (le_max_left _ _),?_⟩
  intro t A pt lo hi
  have b := (mul_le_mul_of_nonneg_right (le_max_left _ _) pt.le).trans lo
  obtain ⟨k,L,jl,m,n,l,h⟩ := e t A pt b hi
  have one : (1:ℝ) ≤ J := by exact_mod_cast pj
  refine ⟨k,L,pj.trans_le jl,m,?_,cost L jl,?_,h,l,
    (mul_le_mul_of_nonneg_right (le_max_right _ _) pt.le).trans lo⟩
  · exact n.trans (mul_le_mul_of_nonneg_right
      (by linarith [one_div_le_one_div_of_le (by norm_num) one]) pt.le)
  · unfold size
    rw [show (4:ℝ)/J = 4*(1/J) by ring] at fee
    linarith only [mul_le_mul_of_nonneg_left m discount.le,
      mul_le_mul_of_nonneg_right fee pt.le,n]

end
end V88.GridPrice
