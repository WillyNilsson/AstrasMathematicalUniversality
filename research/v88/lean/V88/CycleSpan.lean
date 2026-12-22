import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.SpecificLimits.Basic

/-! Signed normalized differences of additive observations on a compact
space. No multiplication of unrelated real observations is presumed. -/
namespace V88.Cycle
open Set Topology Filter

noncomputable section
variable {X : Type} [TopologicalSpace X] (E : AddSubmonoid C(X, ℝ))

def ratios : AddSubgroup C(X, ℝ) where
  carrier := {f | ∃ n : ℕ, 0 < n ∧ ∃ a ∈ E, ∃ b ∈ E, ∀ x, (n:ℝ)*f x = a x - b x}
  zero_mem' := ⟨1,by decide,0,E.zero_mem,0,E.zero_mem,by simp⟩
  add_mem' := by
    rintro f g ⟨n,hn,a,ha,b,hb,h⟩ ⟨m,hm,c,hc,d,hd,k⟩
    refine ⟨n*m,Nat.mul_pos hn hm,m • a + n • c,E.add_mem (E.nsmul_mem ha _)
       (E.nsmul_mem hc _),m • b+n • d,E.add_mem (E.nsmul_mem hb _)
       (E.nsmul_mem hd _),?_⟩
    intro x
    simp only [Nat.cast_mul,ContinuousMap.add_apply,ContinuousMap.smul_apply]
    simp only [nsmul_eq_mul]
    linear_combination (m:ℝ)*h x + (n:ℝ)*k x
  neg_mem' := by
    rintro f ⟨n,hn,a,ha,b,hb,h⟩
    exact ⟨n,hn,b,hb,a,ha,fun x => by rw [ContinuousMap.neg_apply,mul_neg,h,neg_sub]⟩

theorem member {a} (h : a ∈ E) : a ∈ ratios E :=
  ⟨1,by decide,a,h,0,E.zero_mem,by simp⟩

theorem ratio {a} (h : a ∈ ratios E) (i j : ℕ) (hj : 0 < j) :
    ((i:ℝ)/j) • a ∈ ratios E := by
  obtain ⟨n,hn,f,hf,g,hg,p⟩ := h
  refine ⟨n*j,Nat.mul_pos hn hj,i • f,E.nsmul_mem hf _,i • g,E.nsmul_mem hg _,?_⟩
  intro x
  simp only [Nat.cast_mul,ContinuousMap.smul_apply]
  simp only [nsmul_eq_mul,smul_eq_mul]
  have h : (0:ℝ) < j := by exact_mod_cast hj
  field_simp
  linear_combination (i:ℝ)*p x

theorem scaled {a} (h : a ∈ ratios E) (r : ℝ) :
    r • a ∈ (ratios E).topologicalClosure := by
  have pos (s : ℝ) (hs : 0 ≤ s) : s • a ∈ (ratios E).topologicalClosure := by
    have lim := ((tendsto_nat_floor_mul_div_atTop hs).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).smul_const a
    apply (ratios E).isClosed_topologicalClosure.mem_of_tendsto lim
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact subset_closure (s := (ratios E : Set C(X, ℝ))) (ratio E h _ n hn)
  rcases le_total 0 r with l|l
  · exact pos _ l
  simpa using (ratios E).topologicalClosure.neg_mem (pos _ (neg_nonneg.mpr l))

end
end V88.Cycle
