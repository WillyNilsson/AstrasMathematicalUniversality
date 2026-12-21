import V88.AppendLetter

/-! Intertwining every matrix entry with the relation map. -/

noncomputable section

open LinearMap Matrix

namespace V88.Dual

variable {H V U W : Type*} [Fintype H] [Fintype V]
    [AddCommGroup U] [Module ℚ U] [AddCommGroup W] [Module ℚ W]

abbrev Gate (H W : Type*) [AddCommGroup W] [Module ℚ W] :=
  H → H → W →ₗ[ℚ] W

/-- S on the existing slots and B on the newly appended slot. -/
def append (S : Gate H W) (B : Array4 H V ℚ) : Gate H (V → W) :=
  fun i j => LinearMap.pi fun s =>
    ∑ k : H, ∑ t : V, B (k,s) (j,t) •
      (S i k).comp (LinearMap.proj t)

theorem append_apply (S : Gate H W) (B : Array4 H V ℚ) (i j : H) (x : V → W) (s : V) :
    append S B i j x s = ∑ k : H, ∑ t : V, B (k,s) (j,t) • S i k (x t) := by
  simp [append, LinearMap.sum_apply]

/-- Passing the preceding slot through the projection onto its quotient. -/
def links (A : Array4 H V ℚ) (c : V → U →ₗ[ℚ] W) (P : Gate H U) (S : Gate H W) : Prop :=
  ∀ i j t x, S i j (c t x) =
    ∑ h : H, ∑ l : V, A (h,l) (j,t) • c l (P i h x)

variable [DecidableEq H] [DecidableEq V]

def cancels (A B : Array4 H V ℚ) : Prop :=
  ∀ h j l s, (∑ k : H, ∑ t : V, A (h,l) (k,t) * B (k,s) (j,t)) =
    (if h = j then (1:ℚ) else 0) * (if l = s then 1 else 0)

/-- This condition is exactly ordinary inversion followed by block transpose. -/
theorem cancels_of_right_inverse {A B : Array4 H V ℚ} (h : A * B = 1) :
    cancels A (vertical B) := by
  intro i j l s
  have he := congrFun (congrFun h (i,l)) (j,s)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at he
  change (∑ k : H, ∑ t : V, A (i,l) (k,t) * B (k,t) (j,s)) = _
  rw [he]
  by_cases hij : i = j <;> by_cases hls : l = s <;>
    simp [Matrix.one_apply,hij,hls]

/-- A common embedded copy of the preceding gate on all horizontal entries. -/
theorem lower_block {A B : Array4 H V ℚ} (h : cancels A B)
    {c : V → U →ₗ[ℚ] W} {P : Gate H U} {S : Gate H W} (hl : links A c P S)
    (i j : H) (x : U) :
    append S B i j (relation c x) = relation c (P i j x) := by
  funext s
  rw [append_apply]
  change (∑ k : H, ∑ t : V, B (k,s) (j,t) • S i k (c t x)) = c s (P i j x)
  unfold links at hl
  unfold cancels at h
  simp_rw [hl, Finset.smul_sum, smul_smul]
  have swap (f : H → V → H → V → W) :
      (∑ k, ∑ t, ∑ a, ∑ b, f k t a b) = ∑ a, ∑ b, ∑ k, ∑ t, f k t a b := by
    simpa only [Fintype.sum_prod_type] using
      (Finset.sum_comm (f := fun p : H × V => fun q : H × V => f p.1 p.2 q.1 q.2)
        (s := Finset.univ) (t := Finset.univ))
  rw [swap (fun k t a b => (B (k,s) (j,t) * A (a,b) (k,t)) • c b (P i a x))]
  simp_rw [mul_comm (B _ _), ← Finset.sum_smul, h]
  simp

end V88.Dual
