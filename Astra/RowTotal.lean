module

public import Astra.RowAverage

/-!
# From one row to all rows

Replacing one coordinate by a uniform label preserves the uniform law
on full assignments. Pascal's rule sums the guaranteed improvement.
No independence between rows is needed.
-/
@[expose] public section

namespace Astra.Hamming.Sequential
open Finset Green40Leaders Green40Record Real
open scoped Classical
noncomputable section

variable {m d q r e u P a : ℕ} {Y : Type} [AddCommGroup Y] {c : Fin m → Y}
  {S : Finset (Fin m)} {i : Fin m} {y : Y} {F : Finset (Finset (Fin m))}

variable [Fintype Y]

def swapAt (i : Fin m) (p : (Fin m → Y) × Y) :=
  (Function.update p.1 i p.2,p.1 i)

omit [AddCommGroup Y] [Fintype Y] in
theorem swapTwice (i : Fin m) : Function.Involutive (swapAt (Y:=Y) i) := by
  rintro ⟨f,y⟩
  simp [swapAt]

omit [AddCommGroup Y] in
theorem replaceLabel (i : Fin m) (f : (Fin m → Y) → ℝ) :
    (∑ c, ∑ v, f (Function.update c i v)) = Fintype.card Y * ∑ c, f c := by
  let e := (swapTwice (Y:=Y) i).toPerm
  have h := Equiv.sum_comp e (fun p => f p.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  change (∑ c, ∑ v, f (Function.update c i v)) = ∑ c, ∑ _v : Y, f c at h
  simpa only [sum_const,card_univ,nsmul_eq_mul,←mul_sum] using h

def exposure (d m q e k P : ℕ) :=
  ((k.choose (d+1):ℝ) - k * (penalty d m q e:ℝ))/P

theorem exposure_add (d m q e k P : ℕ) :
    exposure d m q e (k+1) P = exposure d m q e k P + chance d m q e k P := by
  unfold exposure chance
  rw [Nat.choose_succ_succ]
  push_cast
  ring

theorem average {z : ℝ} (hz : 0 ≤ z) (S : Finset (Fin m)) (d q e : ℕ) (y : Y) :
    (∑ c, row z d q e c S y) ≤
      exp (z*q-decay z (exposure d m q e S.card (Fintype.card Y))) *
        Fintype.card (Fin m → Y) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [card_empty,exposure,Nat.choose_eq_zero_of_lt (by omega : 0<d+1)]
    simp only [Nat.cast_zero,zero_mul,sub_zero,zero_div,decay]
    apply (sum_le_sum (g:=fun _ => exp (z*q)) ?_).trans_eq
    · rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
    intro c _
    unfold row charge
    split_ifs
    · exact exp_le_exp.mpr (sub_le_self _ (by positivity))
    all_goals exact (exp_pos _).le
  | @insert i S hi ih =>
    let p := chance d m q e S.card (Fintype.card Y)
    have h := sum_le_sum (s:=univ) (fun c _ => row_mean hz hi d q e c y)
    rw [replaceLabel i (fun x => row z d q e x (insert i S) y),←mul_sum,←mul_sum] at h
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card Y by
      exact_mod_cast Fintype.card_pos)
    apply h.trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih
      (Nat.cast_nonneg _)) (exp_pos _).le).trans_eq
    rw [card_insert_of_notMem hi,exposure_add]
    rw [show ∀ x y, decay z (x+y)=decay z x + decay z y by intros;unfold decay;ring]
    rw [show ∀ a b c : ℝ, a-(b+c) = -c+(a-b) by intros;ring,exp_add]
    ring

theorem totalAverage {z t : ℝ} (hz : 0 ≤ z) (d m q e : ℕ)
    (low : z*q + t ≤ decay z (exposure d m q e m (Fintype.card Y))) :
    (∑ c : Fin m → Y, ∑ y, row z d q e c univ y) ≤
      exp (-t) * Fintype.card Y * Fintype.card (Fin m → Y) := by
  rw [sum_comm]
  apply (sum_le_sum (fun y _ => average hz univ d q e y)).trans
  rw [sum_const,card_univ,nsmul_eq_mul,card_univ,Fintype.card_fin,←mul_assoc,
    mul_comm (↑(Fintype.card Y):ℝ)]
  gcongr
  linarith

end
end Astra.Hamming.Sequential
