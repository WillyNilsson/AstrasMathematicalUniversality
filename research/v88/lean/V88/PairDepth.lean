import V88.PairBinary
import Mathlib.RingTheory.Valuation.Basic

/-! Best nonarchimedean error at binary size. The four matrices
implementing a change of basis may have arbitrary denominators. -/
namespace V88.Pairing
open Matrix
noncomputable section

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) {d : Γ}

def close (d : Γ) (U V : Mat K) : Prop := ∀ i j, v (U i j - V i j) ≤ d

theorem small (U : Mat K) (h : close v d U 0) : v U.det ≤ d^2 := by
  have hs (i j : B) : v (U i j) ≤ d := by simpa using h i j
  rw [det_fin_two,sq]
  refine (v.map_sub _ _).trans (max_le ?_ ?_) <;>
    rw [map_mul] <;> exact mul_le_mul (hs _ _) (hs _ _) zero_le zero_le

theorem large (hd : d < 1) (U : Mat K) (h : close v d U 1) : v U.det = 1 := by
  have hh (i : B) : v (U i i) = 1 := by
    have hc : v (U i i - 1) < v 1 := by simpa using (h i i).trans_lt hd
    exact (v.map_eq_of_sub_lt hc).trans (map_one _)
  have ho : v (U 0 1) < 1 := by simpa using (h 0 1).trans_lt hd
  have hp : v (U 1 0) < 1 := by simpa using (h 1 0).trans_lt hd
  have main : v (U 0 0 * U 1 1) = 1 := by rw [map_mul,hh,hh,mul_one]
  refine (v.map_eq_of_sub_lt ?_).trans main
  rw [main,det_fin_two,sub_right_comm,sub_self,zero_sub,Valuation.map_neg,map_mul]
  exact (mul_le_of_le_one_right zero_le hp.le).trans_lt ho

theorem off (U V : Mat K) (hu : close v d U 0) (hv : close v d V 0) :
    v (polar U V) ≤ d^2 := by
  have huv : close v d (U+V) 0 := by
    intro i j
    simp only [Matrix.add_apply,Matrix.zero_apply,sub_zero]
    exact (v.map_add _ _).trans (max_le (by simpa using hu i j) (by simpa using hv i j))
  exact (v.map_sub _ _).trans (max_le ((v.map_sub _ _).trans
    (max_le (small v _ huv) (small v _ hu))) (small v _ hv))

theorem precision (hd : d < 1) (p q r s : B → K) (C D : Mat K)
    (h00 : close v d (slice p q C D) 1) (h11 : close v d (slice r s C D) 1)
    (h01 : close v d (slice p s C D) 0) (h10 : close v d (slice r q C D) 0) :
    v 2 ≤ d := by
  obtain ⟨a,b,ha,hb,hp⟩ := square_roots p q r s C D
  have ha' : v a = 1 := by
    have ht : (v a)^2 = 1^2 := by
      rw [← map_pow,ha,map_mul,large v hd _ h00,large v hd _ h11,mul_one,one_pow]
    exact le_antisymm ((sq_le_sq₀ zero_le zero_le).mp ht.le)
      ((sq_le_sq₀ zero_le zero_le).mp ht.ge)
  have hb' : v b ≤ d^2 := by
    rw [← sq_le_sq₀ zero_le zero_le,← map_pow,hb,map_mul,sq (d^2)]
    exact mul_le_mul (small v _ h01) (small v _ h10) zero_le zero_le
  have h2 : v 2 ≤ 1 := by
    simpa only [one_add_one_eq_two,map_one,max_self] using v.map_add 1 1
  have he : v (4*a) ≤ d^2 := by
    rw [← sub_add_cancel (4*a) (2*b),← hp]
    refine (v.map_add _ _).trans (max_le (off v _ _ h01 h10) ?_)
    rw [map_mul]
    exact (mul_le_mul h2 hb' zero_le zero_le).trans (one_mul _).le
  rw [map_mul,ha',mul_one,show (4 : K) = 2^2 by ring,map_pow] at he
  exact (sq_le_sq₀ zero_le zero_le).mp he

end
end V88.Pairing
