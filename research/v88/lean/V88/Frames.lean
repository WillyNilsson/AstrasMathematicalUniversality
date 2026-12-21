import V88.FullAction

/-! The adjacent-pair quotients exist together, at every depth.
No choice of unrelated optimizing gates or of bases is needed. -/

noncomputable section

open LinearMap Module

namespace V88.Dual

variable {H V : Type} [Fintype H] [Fintype V] [DecidableEq H] [DecidableEq V]

/-- At step n, U is the n-slot vertical space and W the next one.
P and S are the induced gates on these two spaces. -/
structure Frame (A : Array4 H V ℚ) where
  U : Type
  W : Type
  [addU : AddCommGroup U]
  [addW : AddCommGroup W]
  [modU : Module ℚ U]
  [modW : Module ℚ W]
  [finU : FiniteDimensional ℚ U]
  [finW : FiniteDimensional ℚ W]
  c : V → U →ₗ[ℚ] W
  inj : ∀ i, Function.Injective (c i)
  P : Gate H U
  S : Gate H W
  prev : Function.Surjective (act P)
  curr : Function.Surjective (act S)
  linked : links A c P S

attribute [local instance] Frame.addU Frame.addW Frame.modU Frame.modW Frame.finU Frame.finW

variable {A B C : Array4 H V ℚ}

theorem atom_onto (H : Type) [Fintype H] [DecidableEq H] :
    Function.Surjective (act (emptyGate H)) := by
  intro x
  refine ⟨x,?_⟩
  funext i
  unfold act
  rw [Finset.sum_eq_single i]
  · simp [emptyGate]
  · intro j _ hj
    simp [emptyGate, Ne.symm hj]
  · simp

def firstFrame (h : A * B = 1) : Frame A where
  U := ℚ
  W := V → ℚ
  c := LinearMap.single ℚ (fun _ : V => ℚ)
  inj i := by
    intro x y he
    simpa using congrFun he i
  P := emptyGate H
  S := firstGate A
  prev := atom_onto H
  curr := first_onto h
  linked := first_links A

variable [Nontrivial V]

def advance (f : Frame A) (h : cancels A B) (hb : B * C = 1) : Frame B where
  U := f.W
  W := NewSpace f.c
  c := letter f.c
  inj := letter_injective f.c f.inj
  P := f.S
  S := quotientGate h f.linked
  prev := f.curr
  curr := quotient_onto h f.linked (append_onto hb f.S f.curr)
  linked := next_links h f.linked

theorem advance_dims (f : Frame A) (h : cancels A B) (hb : B * C = 1) :
    finrank ℚ f.U + finrank ℚ (advance f h hb).W = Fintype.card V * finrank ℚ f.W :=
  dims f.c f.inj

variable (T D : ℕ → Array4 H V ℚ) (hi : ∀ n, T n * D n = 1)
    (ht : ∀ n, T (n+1) = vertical (D n))

include hi ht in
omit [Nontrivial V] in
theorem consecutive (n : ℕ) : cancels (T n) (T (n+1)) := by
  rw [ht]
  exact cancels_of_right_inverse (hi n)

def frames : (n : ℕ) → Frame (T n)
  | 0 => firstFrame (hi 0)
  | n+1 => advance (frames n) (consecutive T D hi ht n) (hi (n+1))

def size (n : ℕ) := finrank ℚ (frames T D hi ht n).U

theorem initial : size T D hi ht 0 = 1 := by
  change finrank ℚ ℚ = 1
  simp

theorem after_one : size T D hi ht 1 = Fintype.card V := by
  change finrank ℚ (V → ℚ) = Fintype.card V
  exact Module.finrank_pi ℚ

theorem recurrence (n : ℕ) :
    size T D hi ht n + size T D hi ht (n+2) = Fintype.card V * size T D hi ht (n+1) :=
  advance_dims (frames T D hi ht n) (consecutive T D hi ht n) (hi (n+1))

end V88.Dual
