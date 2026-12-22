import V88.TraceRead

/-! A pair of complementary perturbations. A single price sees
opposite slopes. The two separate optimizations can disagree. -/
namespace V88.TraceLoss
noncomputable section

variable {Ω : Type*}

def Minimum (f : Ω → ℝ) (x : ℝ) := (∀ p, x ≤ f p) ∧ ∃ p, f p = x

theorem pair {b s : Ω → ℝ} {a u v d e c t : ℝ} (pos : 0 ≤ t)
    (start : Minimum b a)
    (left : Minimum (fun p => b p+t*s p) u)
    (right : Minimum (fun p => b p+t*(c-s p)) v)
    (bot : Minimum s d) (top : Minimum (fun p => -s p) (-e)) :
    Minimum (fun p => (b p+t*s p)+(b p+t*(c-s p))) (2*a+t*c) ∧
    0 ≤ 2*a+t*c-u-v ∧ 2*a+t*c-u-v ≤ t*(e-d) ∧
    ∀ x y, s x = d → s y = e → t*(e-d)-(b x+b y-2*a) ≤ 2*a+t*c-u-v := by
  obtain ⟨p,hp⟩ := start.2
  obtain ⟨q,hq⟩ := left.2
  obtain ⟨r,hr⟩ := right.2
  have hp₁ := left.1 p
  have hp₂ := right.1 p
  dsimp at hp₁ hp₂ hq hr
  refine ⟨⟨fun i => ?_,p,?_⟩,?_,?_,?_⟩
  · linarith only [start.1 i]
  · linarith only [hp]
  · linarith only [hp,hp₁,hp₂]
  · have a₁ := mul_le_mul_of_nonneg_left (bot.1 q) pos
    have a₂ := mul_le_mul_of_nonneg_left (neg_le_neg_iff.mp (top.1 r)) pos
    linarith only [a₁,a₂,hq,hr,start.1 q,start.1 r]
  · intro x y hx hy
    have i := left.1 x
    have j := right.1 y
    dsimp at i j
    rw [hx] at i
    rw [hy] at j
    linarith only [i,j]

end
end V88.TraceLoss
