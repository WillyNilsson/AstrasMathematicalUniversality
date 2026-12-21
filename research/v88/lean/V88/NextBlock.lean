import V88.RelationBlock

/-! The next gate on the quotient and the induction invariant. -/

noncomputable section

open LinearMap

namespace V88.Dual

variable {H V U W : Type*} [Fintype H] [Fintype V] [DecidableEq H] [DecidableEq V]
    [AddCommGroup U] [Module ℚ U] [AddCommGroup W] [Module ℚ W]

variable {A B : Array4 H V ℚ} {c : V → U →ₗ[ℚ] W} {P : Gate H U} {S : Gate H W}

theorem stable (h : cancels A B) (hl : links A c P S) (i j : H) :
    LinearMap.range (relation c) ≤
      (LinearMap.range (relation c)).comap (append S B i j) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨P i j x, (lower_block h hl i j x).symm⟩

def quotientGate (h : cancels A B) (hl : links A c P S) : Gate H (NewSpace c) :=
  fun i j => (LinearMap.range (relation c)).mapQ (LinearMap.range (relation c))
    (append S B i j) (stable h hl i j)

theorem project_gate (h : cancels A B) (hl : links A c P S) (i j : H) (x : V → W) :
    quotientGate h hl i j ((LinearMap.range (relation c)).mkQ x) =
    (LinearMap.range (relation c)).mkQ (append S B i j x) := rfl

omit [DecidableEq H] in
theorem append_letter (S : Gate H W) (B : Array4 H V ℚ)
    (i j : H) (t : V) (x : W) :
    append S B i j (Pi.single t x) =
      ∑ a : H, ∑ b : V, B (a,b) (j,t) • (Pi.single b (S i a x) : V → W) := by
  funext s
  rw [append_apply]
  simp [Finset.sum_apply, Pi.single_apply, apply_ite, eq_comm (a := s)]

/-- The diagonal block on the new quotient obeys exactly the same
entry formula as its predecessor with B in place of A. -/
theorem next_links (h : cancels A B) (hl : links A c P S) :
    links B (letter c) S (quotientGate h hl) := by
  intro i j t x
  change quotientGate h hl i j ((LinearMap.range (relation c)).mkQ (Pi.single t x)) = _
  rw [project_gate, append_letter]
  simp only [map_sum,map_smul]
  rfl

def emptyGate (H : Type*) [DecidableEq H] : Gate H ℚ :=
  fun i j => if i = j then LinearMap.id else 0

def firstGate (A : Array4 H V ℚ) : Gate H (V → ℚ) :=
  fun i j => LinearMap.pi fun s => ∑ t : V, A (i,s) (j,t) • LinearMap.proj t

theorem first_links (A : Array4 H V ℚ) :
    links A (LinearMap.single ℚ (fun _ : V => ℚ)) (emptyGate H) (firstGate A) := by
  intro i j t x
  funext s
  simp [firstGate, emptyGate, LinearMap.sum_apply, Pi.single_apply, Finset.sum_apply,
    mul_ite, eq_comm (a := s)]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

end V88.Dual
