import V88.PairNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A two-dimensional plane admits a normalized basis whose evaluation
at two coordinates is the identity. No discreteness is required. -/
namespace V88.Pairing
open Matrix Finset
noncomputable section

variable {K Γ H : Type} [Field K] [Fintype H] [DecidableEq H]

omit [DecidableEq H] in
theorem nonzero_minor {Z : Type} [DecidableEq Z] (A : Matrix H Z K) (s t : H → K) (i j : Z) (ne : i ≠ j)
    (hs : vecMul s A = Pi.single i 1) (ht : vecMul t A = Pi.single j 1) :
    ∃ a b, s a * t b - s b * t a ≠ 0 := by
  by_contra! h
  have he (a : H) : s a • t = t a • s := by
    funext b
    change s a * t b = t a * s b
    rw [mul_comm (t a)]
    exact sub_eq_zero.mp (h a b)
  have hz : s = 0 := by
    funext a
    have hh := congrArg (fun x => vecMul x A j) (he a)
    simp only [smul_vecMul,hs,ht,Pi.smul_apply,Pi.single_eq_same,
      Pi.single_eq_of_ne ne.symm,smul_eq_mul,mul_zero,mul_one] at hh
    exact hh
  have hi := congrFun hs i
  simp [hz] at hi

variable [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

omit [DecidableEq H] in
theorem pivot (s t : H → K) (hm : ∃ i j, s i * t j - s j * t i ≠ 0) :
    ∃ (i j : H) (a b c d : K), i ≠ j ∧ a*d-b*c ≠ 0 ∧
      (∀ u, v (a*s u + b*t u) ≤ 1) ∧ (∀ u, v (c*s u + d*t u) ≤ 1) ∧
      a*s i + b*t i = 1 ∧ a*s j + b*t j = 0 ∧
      c*s i + d*t i = 0 ∧ c*s j + d*t j = 1 := by
  obtain ⟨i₀,j₀,h₀⟩ := hm
  let f (z : H × H) := v (s z.1 * t z.2 - s z.2 * t z.1)
  obtain ⟨⟨i,j⟩,_,hh⟩ := Finset.exists_max_image univ f ⟨(i₀,j₀), mem_univ _⟩
  let m := s i * t j - s j * t i
  have hp : 0 < v m := (v.pos_iff.mpr h₀).trans_le (hh (i₀,j₀) (mem_univ _))
  have hz := v.pos_iff.mp hp
  have he : i ≠ j := by
    intro he
    apply hz
    simp [m,he]
  have hx (u : H) : (t j / m)*s u + (-s j / m)*t u = (s u * t j - s j * t u)/m := by ring
  have hy (u : H) : (-t i / m)*s u + (s i / m)*t u = (s i * t u - s u * t i)/m := by ring
  refine ⟨i,j,t j/m,-s j/m,-t i/m,s i/m,he,?_,?_,?_,?_,?_,?_,?_⟩
  · have hs : t j/m * (s i/m) - -s j/m * (-t i/m) = m / m^2 := by
      rw [div_mul_div_comm,div_mul_div_comm,← sub_div,sq]
      unfold m
      ring
    rw [hs]
    exact div_ne_zero hz (pow_ne_zero _ hz)
  · intro u
    rw [hx,v.map_div,div_le_one₀ hp]
    exact hh (u,j) (mem_univ _)
  · intro u
    rw [hy,v.map_div,div_le_one₀ hp]
    exact hh (i,u) (mem_univ _)
  · rw [hx]
    exact div_self hz
  · rw [hx,sub_self,zero_div]
  · rw [hy,sub_self,zero_div]
  · rw [hy]
    exact div_self hz

end
end V88.Pairing
