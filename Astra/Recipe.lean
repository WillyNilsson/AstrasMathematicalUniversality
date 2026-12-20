module

public import Astra.LogRate

/-!
# Arithmetic of the dyadic coloring construction

A recipe records the width it uses, the denominator it credits, and
the exponent of the dyadic size before any colors were discarded.
The inequalities allow padding, shrinking, products, and line covers
even if no such combinatorial objects exist. A lower bound in this
model concerns the nominal estimates alone. No restriction is imposed
on arbitrary codes, actual center counts, or alternative methods.
-/
@[expose] public section

namespace Astra.Recipe
open Real
noncomputable section

/-- Width w, credited denominator t, ideal dyadic size 2^a. -/
inductive Builds : ℕ → ℕ → ℕ → Prop where
  | seed {w a : ℕ} (size : 2^a ≤ w) : Builds w (2^a) a
  | product {w t a v u b : ℕ} (l : Builds w t a) (r : Builds v u b) :
      Builds (w*v) (t*u) (a+b)
  | project {w t a q s v : ℕ} (prev : Builds w t a) (pos : 0 < q)
      (shrink : q ≤ t) (degree : 0 < s) (width : w*q^s ≤ v*q) :
      Builds v (q^s) (a*s)

variable {w t a v u b q s h : ℕ}

/-- A line cover of q^s symbols by h images of size ≤ q, each containing
zero, satisfies the span premise by the union bound. -/
theorem widthFloor (qp : 0 < q) (wq : q ≤ w) (hp : 0 < h)
    (span : q^s ≤ 1+(q-1)*h) (fit : 1+(w-1)*h ≤ v) :
    w*q^s ≤ v*q := by
  have hw : w-1+1=w := Nat.sub_add_cancel (by omega)
  have hq : q-1+1=q := Nat.sub_add_cancel qp
  have low := Nat.mul_le_mul_left w span
  have high := Nat.mul_le_mul_right q fit
  have d := Nat.mul_le_mul_right (w-q) hp
  have e := Nat.sub_add_cancel wq
  linarith only [low,high,d,congrArg (fun x => w*h*x) hq,congrArg (fun x => q*h*x) hw,
    e,congrArg (fun x => x*h) e]

theorem Builds.bounds (r : Builds w t a) : 0 < t ∧ t ≤ w ∧ t ≤ 2^a := by
  induction r with
  | seed h => exact ⟨by positivity,h,le_rfl⟩
  | product l r l' r' =>
    rw [pow_add]
    exact ⟨Nat.mul_pos l'.1 r'.1,Nat.mul_le_mul l'.2.1 r'.2.1,Nat.mul_le_mul l'.2.2 r'.2.2⟩
  | @project w t a q s v prev pos shrink _ width ih =>
    rw [pow_mul]
    have b : q ≤ w := shrink.trans ih.2.1
    refine ⟨by positivity,Nat.le_of_mul_le_mul_right ?_ pos,Nat.pow_le_pow_left
      (shrink.trans ih.2.2) s⟩
    rw [mul_comm (q^s)]
    exact (Nat.mul_le_mul_right _ b).trans width

theorem Builds.line (r : Builds w t a) (pos : 0 < q) (shrink : q ≤ t)
    (degree : 0 < s) (hp : 0 < h) (span : q^s ≤ 1+(q-1)*h)
    (fit : 1+(w-1)*h ≤ v) : Builds v (q^s) (a*s) :=
  r.project pos shrink degree (widthFloor pos (shrink.trans r.bounds.2.1) hp span fit)

theorem Builds.merge (r : Builds w t a) (pos : 0 < q) (shrink : q ≤ t)
    (fit : w ≤ v) : Builds v q a := by
  have y := r.project (s:=1) (v:=v) pos shrink (by decide)
    (by simpa using Nat.mul_le_mul_right q fit)
  simpa using y

def cost (w t : ℕ) : ℝ := log w - log t
def loss (t a : ℕ) : ℝ := (a:ℝ)*log 2 - log t

theorem cost_nonneg (tp : 0 < t) (le : t ≤ w) : 0 ≤ cost w t :=
  sub_nonneg.mpr (log_le_log (by positivity) (by exact_mod_cast le))

theorem cost_ratio (tp : 0 < t) (wp : 0 < w) : cost w t = log ((w:ℝ)/t) :=
  (log_div (by positivity) (by positivity)).symm

theorem cost_mono (wp : 0 < w) (le : w ≤ v) (q : ℕ) : cost w q ≤ cost v q :=
  sub_le_sub (log_le_log (by positivity) (by exact_mod_cast le)) le_rfl

theorem cost_product (p : Builds w t a) (r : Builds v u b) :
    cost (w*v) (t*u) = cost w t + cost v u := by
  obtain ⟨pt,wt,_⟩ := p.bounds
  obtain ⟨pu,vu,_⟩ := r.bounds
  have wp := pt.trans_le wt
  have vp := pu.trans_le vu
  simp only [cost,Nat.cast_mul,log_mul (show (w:ℝ) ≠ 0 by positivity) (show (v:ℝ) ≠ 0 by positivity),
    log_mul (show (t:ℝ) ≠ 0 by positivity) (show (u:ℝ) ≠ 0 by positivity)]
  ring

theorem loss_product (tp : 0 < t) (up : 0 < u) (a b : ℕ) :
    loss (t*u) (a+b) = loss t a + loss u b := by
  simp only [loss,Nat.cast_mul,Nat.cast_add,
    log_mul (show (t:ℝ) ≠ 0 by positivity) (show (u:ℝ) ≠ 0 by positivity)]
  ring

theorem cost_project (wp : 0 < w) (qp : 0 < q) (width : w*q^s ≤ v*q) :
    cost w q ≤ cost v (q^s) := by
  have vp : 0 < v := Nat.pos_of_ne_zero (fun e => by
    rw [e,zero_mul] at width
    exact (by positivity : 0 < w*q^s).not_ge width)
  rw [cost_ratio qp wp,cost_ratio (by positivity) vp]
  apply log_le_log (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast width

theorem loss_project (a q s : ℕ) : loss (q^s) (a*s) = (s:ℝ)*loss q a := by
  simp only [loss,Nat.cast_mul,Nat.cast_pow,log_pow]
  ring

end
end Astra.Recipe
