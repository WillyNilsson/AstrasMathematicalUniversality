import V87.Geometry

/-! A uniform alphabet can approximate a smaller one to within one binary
question, even when their sizes are coprime. Order the same rectangle first
in rows of length m and then in rows of length q. A row of length q ≤ m
meets at most two rows of length m. -/

open Function Finset Discrete Real
open Fintype (card)

namespace V87

private theorem next_row {a b k i m q : ℕ} (hm : 0 < m) (ba : a < m) (bi : i < q)
    (bound : q ≤ m) (eq : a + m * b = i + q * k) :
    b = (q * k) / m ∨ b = (q * k) / m + 1 := by
  have x : (q * k) / m < b + 1 := by
    rw [Nat.div_lt_iff_lt_mul hm, add_mul, one_mul, mul_comm b m]
    omega
  have y : b - 1 ≤ (q * k) / m := by
    rw [Nat.le_div_iff_mul_le hm, mul_comm, Nat.mul_sub, mul_one]
    omega
  omega

variable {Ω Λ α β : Type} [Fintype Ω] [Nonempty Ω] [Fintype Λ] [Nonempty Λ]

omit [Nonempty Ω] in
/-- Recover each reading from the other and one and the same Boolean. -/
theorem one_bit (size : card Ω ≤ card Λ) :
    ∃ (e : Ω × Λ ≃ Λ × Ω) (b : Λ → ℕ) (c : Ω × Λ → Bool),
      (Prod.fst : Ω × Λ → Ω).FactorsThrough (fun x => (b (e x).1, c x)) ∧
      (fun x => b (e x).1).FactorsThrough (fun x => (x.1, c x)) := by
  let f := Fintype.equivFin Ω
  let g := Fintype.equivFin Λ
  let l := (Equiv.prodCongr f g).trans finProdFinEquiv
  let r := (Equiv.prodCongr g f).trans finProdFinEquiv
  let e := l.trans ((finCongr (mul_comm (card Ω) (card Λ))).trans r.symm)
  let b := fun y => (card Ω * (g y).val) / card Λ
  have rows (x : Ω × Λ) : (f x.1).val = b (e x).1 ∨ (f x.1).val = b (e x).1 + 1 := by
    refine next_row Fintype.card_pos (g x.2).isLt (f (e x).2).isLt size ?_
    have eq : (l x).val = (r (e x)).val := by simp [e]
    simpa only [l, r, Equiv.trans_apply, finProdFinEquiv_apply_val, Equiv.prodCongr_apply,
      Prod.map_fst, Prod.map_snd] using eq
  let c := fun x => decide ((f x.1).val ≠ b (e x).1)
  have carry (x : Ω × Λ) : (f x.1).val = b (e x).1 + if c x then 1 else 0 := by
    rcases rows x with h | h <;> simp [h, c]
  refine ⟨e, b, c, ?_, ?_⟩
  · intro x y h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact f.injective (Fin.ext (by rw [carry, carry, h₁, h₂]))
  · intro x y h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have same := carry x
    rw [h₁, h₂, carry y] at same
    exact (Nat.add_right_cancel same).symm

namespace Readings

variable (R : Readings)

private theorem known (f : Ω → α) (g : Ω → β) (c : Ω → Bool)
    (h : g.FactorsThrough (fun x => (f x, c x))) :
    univ.entropy (fun x => (f x, g x)) - univ.entropy f ≤ log 2 := by
  have sub : (fun x => (f x, g x)).FactorsThrough (fun x => (f x, c x)) :=
    fun _ _ e => Prod.ext (Prod.mk.inj e).1 (h e)
  have le := Finset.entropy_le_of_factorsThrough (s := univ) sub
  have bit : univ.entropy c ≤ log 2 := by
    simpa using (entropy_le_log_card (X := c) (univ_nonempty (α := Ω))
      (t := univ) fun _ _ => mem_univ _)
  rw [entropy_prod_eq (X := f) (Y := c)] at le
  linarith [(condEntropy_le_entropy (s := univ) (X := c) (Y := f)).trans bit]

theorem close (f : Ω → α) (g : Ω → β) (c : Ω → Bool)
    (fg : f.FactorsThrough (fun x => (g x, c x))) (gf : g.FactorsThrough (fun x => (f x, c x))) :
    R.D f g ≤ 4 * log 2 := by
  let z := fun x => (f x, g x)
  have a := R.nested (f := z) (g := f) (R.covers Ω) fun _ _ e => congrArg Prod.fst e
  have b := R.nested (f := z) (g := g) (R.covers Ω) fun _ _ e => congrArg Prod.snd e
  have h := R.toMeasurements.triangle (R.covers Ω) f g z
  rw [R.toMeasurements.symm (R.covers Ω) f z, R.toMeasurements.symm (R.covers Ω) g z] at h
  have le : univ.entropy z ≤ univ.entropy (fun x => (g x, f x)) :=
    Finset.entropy_le_of_factorsThrough fun _ _ e => congrArg Prod.swap e
  have small : univ.entropy z - univ.entropy f ≤ log 2 := known f g c gf
  linarith [known g f c fg]

end Readings
end V87
