import V88.CycleSpan

/-! Products of k identical inputs and one direct sum give max
up to a bounded cost independent of k. This makes the closure a lattice. -/
namespace V88.Cycle
open Set Topology Filter

noncomputable section
variable {X : Type} [TopologicalSpace X] (E : AddSubmonoid C(X, ℝ))

def softMax : Prop :=
  ∀ a ∈ E, ∀ b ∈ E, ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, 0 < k → ∃ c ∈ E,
    ∀ x, 0 ≤ c x - k*max (a x) (b x) ∧ c x - k*max (a x) (b x) ≤ B

variable [CompactSpace X]

theorem maximum (m : softMax E) {a b : C(X, ℝ)} (ha : a ∈ E) (hb : b ∈ E) :
    a ⊔ b ∈ (ratios E).topologicalClosure := by
  obtain ⟨B,hB,approx⟩ := m a ha b hb
  apply Metric.mem_closure_iff.mpr
  intro ε pos
  obtain ⟨k,hk⟩ := exists_nat_gt (B/ε)
  have kp := lt_of_le_of_lt (div_nonneg hB pos.le) hk
  have pn : 0 < k := by exact_mod_cast kp
  obtain ⟨c,hc,ce⟩ := approx k pn
  let f := ((1:ℝ)/k) • c
  have hf : f ∈ ratios E := by
    simpa [f] using ratio E (member E hc) 1 k pn
  refine ⟨f,hf,lt_of_le_of_lt ?_ (show B/k < ε from (div_lt_iff₀ kp).mpr
    (by linarith [(div_lt_iff₀ pos).mp hk]))⟩
  apply (ContinuousMap.dist_le (div_nonneg hB kp.le)).mpr
  intro x
  rw [dist_comm,Real.dist_eq]
  change |((1:ℝ)/k)*c x - max (a x) (b x)| ≤ B/k
  rw [div_mul_eq_mul_div,one_mul,div_sub' kp.ne',abs_div,abs_of_pos kp,
    abs_of_nonneg (by linarith [(ce x).1])]
  exact div_le_div_of_nonneg_right (by linarith [(ce x).2]) kp.le

theorem ramp (m : softMax E) {f} (hf : f ∈ ratios E) :
    f ⊔ 0 ∈ (ratios E).topologicalClosure := by
  obtain ⟨n,hn,a,ha,b,hb,h⟩ := hf
  let G := ratios E
  let k := (1:ℝ)/n
  have act : MapsTo (fun p : C(X,ℝ) => k • p) (G : Set C(X,ℝ)) G := by
    intro p hp
    simpa [G,k] using ratio E hp 1 n hn
  have t := act.closure (continuous_const_smul k)
    (show a ⊔ b ∈ closure (G : Set C(X,ℝ)) from maximum E m ha hb)
  have u := act.closure (continuous_const_smul k)
    (subset_closure (s := (G : Set C(X,ℝ))) (member E hb))
  have p := G.topologicalClosure.sub_mem t u
  have eq : k • (a ⊔ b) - k • b = f ⊔ 0 := by
    ext x
    have pos : 0 < (n:ℝ) := by exact_mod_cast hn
    simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.sup_apply,
      ContinuousMap.zero_apply,smul_eq_mul,k]
    rcases le_total (a x) (b x) with le|le
    · have h' : f x ≤ 0 := by
        by_contra! p
        linarith [mul_pos pos p,h x]
      rw [max_eq_right le,max_eq_right h',sub_self]
    have h' : 0 ≤ f x := (mul_nonneg_iff_of_pos_left pos).mp (by linarith [h x])
    rw [max_eq_left le,max_eq_left h']
    field_simp
    linarith [h x]
  rw [← eq]
  exact p

end
end V88.Cycle
