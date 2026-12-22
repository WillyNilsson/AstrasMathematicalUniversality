import V88.MinorTerm

/-! Maximizing the sum of the weights plus log absolute determinant.
An inserted value t has threshold min_i (weight_i - log |c_i|). -/

namespace V88.Valued

open Matrix Finset

variable {K n ι : Type} [Field K] [Fintype n] [DecidableEq n]
    (v : AbsoluteValue K ℝ) (g : ι → n → K) (w : ι → ℝ)

def mat (a : n → ι) := Matrix.of (fun i => g (a i))

noncomputable def price (a : n → ι) :=
  (∑ i, w (a i)) + Real.log (v (mat g a).det)

noncomputable def change (a : n → ι) (j : n) (u : n → K) (t : ℝ) :=
  (∑ i, w (a i)) - w (a j) + t + Real.log (v ((mat g a).updateRow j u).det)

def cap (m : ℝ) := ∀ a : n → ι, (mat g a).det ≠ 0 → price v g w a ≤ m

def fit (b : n → ι) (c : n → K) (z : ℝ) :=
  ∀ i, c i ≠ 0 → z ≤ w (b i) - Real.log (v (c i))

theorem replace (m : ℝ) (h : cap v g w m) (a : n → ι) (j : n) (i : ι)
    (hu : ((mat g a).updateRow j (g i)).det ≠ 0) :
    change v g w a j (g i) (w i) ≤ m := by
  let a' := Function.update a j i
  have he : mat g a' = (mat g a).updateRow j (g i) := by
    ext x y
    by_cases h : x = j
    · subst x
      simp [mat,a']
    simp [mat,a',h]
  have hw : w ∘ a' = Function.update (w ∘ a) j (w i) := by
    ext x
    by_cases hi : x = j <;> simp [hi,a']
  have hs : (∑ x, w (a' x)) = w i + ((∑ x, w (a x))-w (a j)) := by
    change (∑ x, (w ∘ a') x) = w i + ((∑ x, (w ∘ a) x) - (w ∘ a) j)
    rw [hw,sum_update_of_mem (mem_univ j)]
    have t := sum_update_of_mem (mem_univ j) (w ∘ a) ((w ∘ a) j)
    rw [Function.update_eq_self] at t
    linarith
  have hh := h a' (he.symm ▸ hu)
  unfold price at hh
  rw [hs,he] at hh
  unfold change
  linarith

theorem upper (hv : IsNonarchimedean v) {m : ℝ} (h : cap v g w m)
    (b : n → ι) (c : n → K) {z : ℝ} (hc : fit v w b c z)
    (u : n → K) (hu : u = ∑ i, c i • mat g b i) (a : n → ι) (j : n) (t : ℝ)
    (hn : ((mat g a).updateRow j u).det ≠ 0) :
    change v g w a j u t ≤ m + t - z := by
  obtain ⟨i,hi,ne,l⟩ := major_term v hv (mat g a) (mat g b) j c u hu hn
  have r := replace v g w m h a j (b i) ne
  change Real.log _ ≤ Real.log (v (c i)) +
      Real.log (v ((mat g a).updateRow j (g (b i))).det) at l
  unfold change at r ⊢
  linarith [hc i hi]

theorem exact_pivot (b : n → ι) (hb : (mat g b).det ≠ 0)
    (c : n → K) (u : n → K) (hu : u = ∑ i, c i • mat g b i)
    (j : n) (hj : c j ≠ 0) (t : ℝ) :
    ((mat g b).updateRow j u).det ≠ 0 ∧
    change v g w b j u t =
      price v g w b + t - (w (b j) - Real.log (v (c j))) := by
  unfold change price
  rw [hu,det_updateRow_sum,smul_eq_mul,v.map_mul,Real.log_mul (v.pos hj).ne' (v.pos hb).ne']
  exact ⟨mul_ne_zero hj hb, by ring⟩

end V88.Valued
