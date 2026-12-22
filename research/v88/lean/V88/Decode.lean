import V88.Ternary

/-!
Two exact identities over the base ring, prior to choosing any embedding.
A zero-one image is an integral combination of signed images. Each signed image
in turn splits into at most 2^r zero-one images with coefficients ±1.
-/

open Finset
open scoped Classical

noncomputable section

namespace V88.Axis

variable {V X : Type} [Fintype V] [DecidableEq V]
    {I : V → Type} [∀ v, Fintype (I v)] {R : Type} [CommRing R] {L : ℕ}

def contract (x : (∀ v, I v) → R) (u : ∀ v, I v → ℤ) : R :=
  ∑ t, (∏ v, (u v (t v) : R)) * x t

theorem distribute {A : V → Type} [∀ v, Fintype (A v)]
    (x : (∀ v, I v) → R) (u : ∀ v, I v → ℤ)
    (c : ∀ v, A v → ℤ) (d : ∀ v, A v → I v → ℤ)
    (h : ∀ v i, u v i = ∑ r, c v r * d v r i) :
    contract x u = ∑ r : (∀ v, A v),
      ((∏ v, c v (r v) : ℤ) : R) * contract x (fun v => d v (r v)) := by
  simp only [contract, h, Int.cast_sum, Int.cast_prod, Int.cast_mul, mul_sum]
  rw [sum_comm (s := (univ : Finset (∀ v, A v)))]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.prod_sum (fun v r => (c v r : R) * (d v r (t v) : R)), sum_mul]
  simp only [prod_mul_distrib, mul_assoc]

def weight (r : V → Fin (L+1)) : ℤ := ∏ v, 2 ^ (r v).val

def base (u : ∀ v, X → I v → Bool) (o : X) (v : V) (i : I v) :=
  Signs.bit (u v o i)

theorem reconstruct (x : (∀ v, I v) → R)
    (u : ∀ v, X → I v → Bool) {D : Rules I L} (valid : ∀ v b, Signs.Code b L (D v b))
    (o : X) :
    contract x (base u o) = ∑ r, (weight r : R) * contract x (rows u D o r) :=
  distribute (A := fun _ => Fin (L+1)) x (base u o) (fun _ n => 2 ^ n.val)
    (fun v => D v (u v o)) fun v => (valid v (u v o)).1

def polarity (b : Bool) : ℤ := if b then 1 else -1

def select (z : ℤ) (b : Bool) : Bool := decide (z = polarity b)

theorem split_letter (z : ℤ) (h : z = -1 ∨ z = 0 ∨ z = 1) :
    z = ∑ b, polarity b * Signs.bit (select z b) := by
  rw [Fintype.sum_bool]
  rcases h with rfl | rfl | rfl <;> decide

def piece (u : ∀ v, X → I v → Bool) (D : Rules I L) (r : V → Fin (L+1))
    (s : V → Bool) (v : V) (o : X) (i : I v) : Bool :=
  select (rows u D o r v i) (s v)

def sign (s : V → Bool) := ∏ v, polarity (s v)

omit [DecidableEq V] in
theorem sign_sq (s : V → Bool) : sign s ^ 2 = 1 := by
  rw [sign, ← prod_pow]
  exact prod_eq_one fun v _ => by cases s v <;> decide

theorem pieces (x : (∀ v, I v) → R)
    (u : ∀ v, X → I v → Bool) {D : Rules I L} (valid : ∀ v b, Signs.Code b L (D v b))
    (o : X) (r : V → Fin (L+1)) :
    contract x (rows u D o r) = ∑ s, (sign s : R) * contract x (base (piece u D r s) o) :=
  distribute (A := fun _ => Bool) x (rows u D o r) (fun _ => polarity)
    (fun v b i => Signs.bit (select (rows u D o r v i) b))
    fun v i => split_letter _ ((valid v (u v o)).2 (r v) i)

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (I v)] in
theorem piece_rel (u : ∀ v, X → I v → Bool) (D : Rules I L)
    (r : V → Fin (L+1)) (s : V → Bool) (v : V) {o o' : X}
    (eq : u v o = u v o') : piece u D r s v o = piece u D r s v o' := by
  funext i
  simp only [piece, rows, eq]

end V88.Axis
