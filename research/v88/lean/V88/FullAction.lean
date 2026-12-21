import V88.NextBlock

/-! Full matrix rank survives the ordered product and quotient operations. -/

noncomputable section

open LinearMap Matrix

namespace V88.Dual

variable {H V U W : Type*} [Fintype H] [Fintype V]
    [AddCommGroup U] [Module ℚ U] [AddCommGroup W] [Module ℚ W]

def act (S : Gate H W) (x : H → W) (i : H) : W := ∑ j : H, S i j (x j)

def full (A : Array4 H V ℚ) (x : H × V → W) (p : H × V) : W :=
  ∑ r : H × V, A p r • x r

theorem full_apply (A : Array4 H V ℚ) (x : H × V → W) (i : H) (s : V) :
    full A x (i,s) = ∑ j : H, ∑ t : V, A (i,s) (j,t) • x (j,t) :=
  Fintype.sum_prod_type _

theorem compose (S : Gate H W) (A : Array4 H V ℚ) (x : H → V → W) (i : H) (s : V) :
    act (append S A) x i s =
      act S (fun j => full A (Function.uncurry x) (j,s)) i := by
  simp only [act,Finset.sum_apply,append_apply,full_apply,map_sum,map_smul,Function.uncurry]
  rw [Finset.sum_comm]

variable [DecidableEq H] [DecidableEq V]

theorem full_cancel {A B : Array4 H V ℚ} (h : A * B = 1) (x : H × V → W) :
    full A (full B x) = x := by
  funext p
  unfold full
  simp_rw [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, h]
  simp [Matrix.one_apply]

omit [DecidableEq H] [DecidableEq V] in
theorem first_full (A : Array4 H V ℚ) (x : H → V → ℚ) (i : H) (s : V) :
    act (firstGate A) x i s = full A (Function.uncurry x) (i,s) := by
  simp [act,firstGate,LinearMap.sum_apply,Finset.sum_apply,full_apply, Function.uncurry]

theorem first_onto {A B : Array4 H V ℚ} (h : A * B = 1) :
    Function.Surjective (act (firstGate A)) := by
  intro x
  refine ⟨Function.curry (full B (Function.uncurry x)), ?_⟩
  funext i s
  rw [first_full, Function.uncurry_curry, full_cancel h]
  rfl

theorem append_onto {A B : Array4 H V ℚ} (h : A * B = 1) (S : Gate H W)
    (hs : Function.Surjective (act S)) :
    Function.Surjective (act (append S A)) := by
  intro x
  choose z hz using fun s : V => hs (fun j => x j s)
  refine ⟨Function.curry (full B fun p => z p.2 p.1), ?_⟩
  funext i s
  rw [compose, Function.uncurry_curry, full_cancel h]
  exact congrFun (hz s) i

theorem quotient_onto {A B : Array4 H V ℚ} (h : cancels A B)
    {c : V → U →ₗ[ℚ] W} {P : Gate H U} {S : Gate H W} (hl : links A c P S)
    (hs : Function.Surjective (act (append S B))) :
    Function.Surjective (act (quotientGate h hl)) := by
  intro x
  let L := LinearMap.range (relation c)
  choose z hz using fun i => L.mkQ_surjective (x i)
  obtain ⟨y,hy⟩ := hs z
  refine ⟨fun i => L.mkQ (y i), ?_⟩
  funext i
  change (∑ j, quotientGate h hl i j (L.mkQ (y j))) = x i
  simp only [L,project_gate,← map_sum]
  exact (congrArg L.mkQ (congrFun hy i)).trans (hz i)

end V88.Dual
