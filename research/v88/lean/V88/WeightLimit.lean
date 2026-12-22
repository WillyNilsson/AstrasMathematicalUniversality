import V88.RayProduct

/-! Continuity of the expression and its reference weights.
An internal sum must have strictly positive width. -/
namespace V88.Stable.Tree
open Real Filter Topology
noncomputable section

variable {ι : Type*}

def smooth : Tree ι → Prop
  | atom _ => True
  | tensor t u => smooth t ∧ smooth u
  | blocks w t u => 0 < w ∧ smooth t ∧ smooth u

theorem limits {A : Type*} {l : Filter A} {g : A → ι → ℝ} {f : ι → ℝ}
    (conv : ∀ i, Tendsto (fun r => g r i) l (𝓝 (f i))) (d : ι → ℝ)
    {t : Tree ι} (ok : smooth t) :
    Tendsto (fun r => val (g r) t) l (𝓝 (val f t)) ∧
    Tendsto (fun r => charge (g r) d t) l (𝓝 (charge f d t)) := by
  induction t with
  | atom i => exact ⟨conv i,tendsto_const_nhds⟩
  | tensor t u a b =>
    obtain ⟨p,h⟩ := a ok.1
    obtain ⟨q,k⟩ := b ok.2
    exact ⟨p.add q,h.add k⟩
  | blocks w t u a b =>
    obtain ⟨pw,ok1,ok2⟩ := ok
    obtain ⟨p,h⟩ := a ok1
    obtain ⟨q,k⟩ := b ok2
    constructor
    · simp only [val,join_eq pw]
      have z := (p.div_const w).rexp.add (q.div_const w).rexp
      exact (z.log (by positivity)).const_mul _
    · have v := ((p.sub q).div_const w).rexp
      have z := v.div (v.const_add 1) (by positivity)
      simp only [charge,blend,share,ite_eq_left pw,Gap.slope]
      exact (z.mul h).add ((z.const_sub 1).mul k)

theorem val_mono {f g : ι → ℝ} (le : ∀ i, f i ≤ g i) (t : Tree ι) :
    val f t ≤ val g t := by
  have l := loss (f := f) (p := g) (d := fun _ => 0)
    (fun i => sub_nonpos.mpr (le i)) t
  have z : charge f (fun _ => 0) t = 0 := by
    simpa using scale f (fun _ => 1) 0 t
  linarith

end
end V88.Stable.Tree
