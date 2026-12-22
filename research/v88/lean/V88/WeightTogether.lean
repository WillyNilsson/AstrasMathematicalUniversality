import V88.WeightResult

/-! A positive weight on each leaf turns equality of the total
and the sum of separate minima into a common optimizing choice. -/
namespace V88.Stable
open Filter Finset
noncomputable section

variable {ι : Type*} [Fintype ι] {d : ℝ → ι → ℝ} {a L : ι → ℝ}

theorem approach (inc : ∀ i, Rising (fun r => d r i))
    (low : ∀ i b, Below (fun r => d r i) b → L i ≤ b)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ r in atTop, ∀ i, L i - ε ≤ d r i := by
  apply eventually_all.mpr
  intro i
  have n : ¬ Below (fun r => d r i) (L i - ε) :=
    fun h => (not_le_of_gt (sub_lt_self _ pos)) (low i _ h)
  unfold Below at n
  push Not at n
  obtain ⟨r,pr,v⟩ := n
  exact (eventually_ge_atTop r).mono fun _ e => v.le.trans (inc i _ _ pr e)

theorem simultaneous (inc : ∀ i, Rising (fun r => d r i))
    (low : ∀ i b, Below (fun r => d r i) b → L i ≤ b)
    (pa : ∀ i, 0 < a i)
    (cap : Below (fun r => ∑ i, a i*d r i) (∑ i, a i*L i)) :
    ∀ i, Below (fun r => d r i) (L i) := by
  intro i r pr
  by_contra! h
  let c := a i*(d r i - L i)
  have cp : 0 < c := mul_pos (pa i) (sub_pos.mpr h)
  let M := ∑ j, a j
  have mp : 0 < M := sum_pos (fun j _ => pa j) ⟨i,mem_univ i⟩
  let ε := c/(2*M)
  have ep : 0 < ε := by unfold ε; positivity
  obtain ⟨R,l,v⟩ := ((eventually_ge_atTop r).and (approach inc low ep)).exists
  have p := cap R (pr.trans_le l)
  have t := single_le_sum (s := univ) (f := fun j => a j*(d R j-L j+ε))
    (fun j _ => mul_nonneg (pa j).le (by linarith [v j])) (mem_univ i)
  have e : ε*(∑ j, a j) = c/2 := by change c/(2*M)*M=c/2; field_simp
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul] at t
  unfold c at e
  nlinarith [mul_le_mul_of_nonneg_left (inc i _ _ pr l) (pa i).le,
    mul_pos (pa i) ep, mul_pos (pa i) (sub_pos.mpr h)]

end
end V88.Stable
