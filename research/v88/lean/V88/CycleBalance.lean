import V88.Orthant

/-! A negative total can be split into a strict local inequality at
each step. The offsets are integral multiples of a prescribed unit. -/
namespace V88.Cycle
open Finset

theorem balance (M : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (hs : ∑ i ∈ range n, M i < 0) {b e : ℝ} (hb : 0 < b) (he : 0 ≤ e) :
    ∃ r : ℕ, 0 < r ∧ ∃ c : ℕ → ℕ, c 0 = c n ∧
      ∀ i < n, r*M i - b*c i + b*c (i+1) + e < 0 := by
  let m := (∑ i ∈ range n, M i) / (n:ℝ)
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have pm : 0 < -m := neg_pos.mpr (div_neg_of_neg_of_pos hs pn)
  let f (i : ℕ) := (∑ j ∈ range i, M j) - i*m
  have start : f 0 = f n := by
    simp [f,m,mul_div_cancel₀ _ pn.ne']
  have step (i : ℕ) : M i + f i - f (i+1) = m := by
    simp only [f,sum_range_succ,Nat.cast_succ]
    ring
  obtain ⟨k,_,top⟩ := exists_max_image (range (n+1)) f ⟨0,by simp⟩
  obtain ⟨r,hr⟩ := exists_nat_gt ((b+e)/(-m))
  have pr : (0:ℝ) < r := lt_trans (div_pos (by linarith) pm) hr
  have lt := (div_lt_iff₀ pm).mp hr
  let c (i : ℕ) := ⌊(r:ℝ)*(f k-f i)/b⌋₊
  have low (i : ℕ) : r*(f k-f i) < (↑(c i):ℝ)*b+b := by
    have h := (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one (r*(f k-f i)/b))
    simpa [c,add_mul] using h
  have hi (i : ℕ) (h : i ≤ n) : (c i:ℝ)*b ≤ r*(f k-f i) := by
    apply (le_div_iff₀ hb).mp
    exact Nat.floor_le (div_nonneg (mul_nonneg pr.le
      (sub_nonneg.mpr (top i (mem_range.mpr (by omega))))) hb.le)
  refine ⟨r,by exact_mod_cast pr,c,by simp only [c,start],?_⟩
  intro i h
  linarith only [low i,hi (i+1) h,congrArg (fun x : ℝ => (r:ℝ)*x) (step i),lt]

theorem impossible (M : ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (hs : 0 ≤ ∑ i ∈ range n, M i) {r b : ℝ} (hr : 0 ≤ r)
    (c : ℕ → ℝ) (hc : c 0 = c n) :
    ¬∀ i < n, r*M i - b*c i + b*c (i+1) < 0 := by
  intro h
  have p := sum_neg (s := range n)
    (f := fun i => r*M i+(b*c (i+1)-b*c i))
    (fun i hi => by linarith [h i (mem_range.mp hi)]) ⟨0,mem_range.mpr hn⟩
  have eq := sum_range_sub (fun i => b*c i) n
  rw [sum_add_distrib,← mul_sum,eq,hc,sub_self,add_zero] at p
  exact p.not_ge (mul_nonneg hr hs)

end V88.Cycle
