import V87.Fibres
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Sum

/-!
Arbitrary nonzero coefficients. Compute a genuine `Price.cost` by maximizing
the local information score plus the average log absolute value.
-/

open Function Finset Real Discrete ModP NumberField IsDedekindDomain
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped NNReal Classical

noncomputable section

namespace V87.Diagonal

variable {S K ι : Type} [Field K] {w : Finset S → ℝ} {v : AbsoluteValue K ℝ}
  (p : Price w v) (s : Finset S) [Fintype ι] (a : ι → K)

open View in
theorem weighted (hs : s.Nonempty) :
    p.cost (copies s (id : ι → ι)) a = soft (w s) (fun i => logBot (v (a i))) := by
  let V := copies s (id : ι → ι)
  let tag (i : ι) (y : V.Space) := if y = V.encode i then (1 : K) else 0
  have e : V.expand a = ∑ i, a i • tag i := by
    funext y
    simp [expand, push_apply, tag, eq_comm]
  change p.cost V a = _
  rw [Price.cost, e, p.direct hs (by rw [supp_layout]; exact supp_copies ..)]
  · simp [p.val_smul, tag, p.val_delta]
  · intro b hb i j x y h hx hy
    simp [tag] at hx hy
    rw [hx.1, hy.1] at h
    exact (V.rel_layout_encode b i j).mp h hb

variable [Nonempty ι]

def partition (d : ℝ) (c : ι → ℝ) := ∑ i, exp (d⁻¹ * c i)

theorem partition_pos (d : ℝ) (c : ι → ℝ) : 0 < partition d c :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem formula (hs : s.Nonempty) (hw : 0 < w s) (ha : ∀ i, a i ≠ 0) :
    p.cost (View.copies s (id : ι → ι)) a =
      ↑(w s * log (partition (w s) (fun i => log (v (a i))))) := by
  have hn := partition_pos (w s) (fun i => log (v (a i)))
  rw [weighted p s a hs, soft, ite_eq_right hw.ne']
  simp only [logBot_of_ne_zero (v.pos (ha _)).ne', scaleBot_coe, expBot_coe]
  rw [← show partition (w s) (fun i => log (v (a i))) =
        ∑ i, exp ((w s)⁻¹ * log (v (a i))) from rfl, logBot_of_ne_zero hn.ne', scaleBot_coe]

def free (d : ℝ) (c : ι → ℝ) (ν : Law ι) := d * ν.ent + ν.avg c

def tilted (d : ℝ) (c : ι → ℝ) : Law ι :=
  Law.ofWeights univ (fun i => exp (d⁻¹ * c i) / partition d c)
    (fun _ _ => mem_univ _) (fun _ => (div_pos (exp_pos _) (partition_pos d c)).le)
    (by rw [← sum_div]; exact div_self (partition_pos d c).ne')

private theorem cross {d : ℝ} (hd : 0 < d) (c : ι → ℝ) (ν : Law ι) :
    d * ν.avg (fun i => -log ((tilted d c).weight i)) + ν.avg c =
      d * log (partition d c) := by
  rw [← Law.avg_const_mul, ← Law.avg_add]
  refine (Law.avg_congr (g := fun _ => d * log (partition d c)) ?_).trans (Law.avg_const _ _)
  intro i _
  rw [tilted, Law.weight_ofWeights, log_div (exp_pos _).ne' (partition_pos d c).ne', log_exp]
  field_simp
  ring

theorem maximum {d : ℝ} (hd : 0 < d) (c : ι → ℝ) :
    free d c (tilted d c) = d * log (partition d c) ∧
    ∀ ν : Law ι, free d c ν ≤ d * log (partition d c) := by
  refine ⟨cross hd c _, fun ν => ?_⟩
  have sub : ν.supp ⊆ (tilted d c).supp := fun i _ =>
    Law.mem_supp_pos.mpr (div_pos (exp_pos _) (partition_pos d c))
  exact (add_le_add_left (mul_le_mul_of_nonneg_left (ν.cross_entropy _ sub) hd.le) _).trans_eq
    (cross hd c ν)

end V87.Diagonal
