module

public import Astra.FieldLines

/-!
# Lifting by an alphabet of composite size

One binary closed-neighborhood coloring is shrunk to q symbols before
projecting on each prime factor. The width loss is bounded independently
of the extension degree s. This independence permits tuning the length.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Astra.Alphabet
open scoped Classical
noncomputable section

variable {b n m u q s z p h t v w j : ℕ} {P A G : Type}

theorem ClosedColors.lines [AddCommGroup P] [AddCommGroup A]
    (colors : ClosedColors b P) {d : Fin h → P →+ A}
    (span : ∀ a, ∃ i x, d i x = a) : ClosedColors (b*h) A := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin h × Fin b) (β:=Fin (b*h))
    (by simp [mul_comm])
  obtain ⟨color,seen⟩ := colors
  let score := fun i w => d i (color w)
  let out := fun x => ∑ i, score i (readBlock f x i)
  refine ⟨out,?_⟩
  intro x a
  obtain ⟨i,c,hc⟩ := span (a-out x)
  rcases seen (readBlock f x i) (color (readBlock f x i)+c) with stay|⟨k,gain⟩
  · have zero : c=0 := add_left_cancel ((add_zero _).trans stay) |>.symm
    rw [zero,map_zero] at hc
    exact Or.inl (sub_eq_zero.mp hc.symm).symm
  · refine Or.inr ⟨f (i,k),?_⟩
    have up : score i (toggle (readBlock f x i) k) = score i (readBlock f x i)+(a-out x) :=
      by simp only [score,gain,map_add,hc]
    exact (changeSum f x i k score _ up).trans (add_sub_cancel _ _)

theorem Lines.scale (line : Lines (prepLength j) q s h) (vp : 0 < v) (small : q ≤ 2^u)
    (enough : prepLength j ≤ 2^v)
    (fit : prepLength j*((((2^u-1)*h)+1)*2^v) ≤ n) :
    ∃ D : Finset (Word n), Exact 2 D ∧ D.card*(prepBase j*(q^s*2^v))^2 ≤ 2*2^n := by
  obtain ⟨P,A,G,_,_,_,_,_,_,order,_,size,⟨_,span⟩,f,r⟩ := line
  obtain ⟨L,field',fin',order',seen'⟩ := dyadicPalette v vp
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin (prepLength j)) (β:=L)
    (by simpa [order'] using enough)
  have cols := (binaryClosed u).shrink (A:=P) (by rw [order,wordCard];exact small)
  have openCols := (cols.lines span).openOne
  obtain ⟨C,cov,price⟩ := prepCover (j:=j) le_rfl
  obtain ⟨D,c,g⟩ := cov.couponLift (openCols.product seen') (prodSpan r (slopeSpan e)) fit
  rw [Fintype.card_prod,size,Fintype.card_prod,order'] at g
  refine ⟨D,c,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^prepLength j by positivity)
  linarith only [Nat.mul_le_mul_right ((prepBase j)^2) g,Nat.mul_le_mul_left (2^n) price]

theorem Lines.pos (l : Lines m q s h) : 0 < h := by
  obtain ⟨P,A,G,_,_,_,_,_,_,_,_,_,⟨_,span⟩,_⟩ := l
  obtain ⟨i,_⟩ := span 0
  exact i.pos

theorem shortProduct (big : 8192 ≤ z) (count : t ≤ 400) :
    z*(z+1)^t ≤ (z+2*t)*z^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,pow_succ,←mul_assoc]
    have h : (z+2*t)*(z+1) ≤ (z+2*(t+1))*z := by nlinarith
    exact (Nat.mul_le_mul_right _ (ih (by omega))).trans (by
      linarith only [Nat.mul_le_mul_right (z^t) h])

theorem roughLines (r : Rough z q) (big : 8192 ≤ z) (sp : 0 < s) (en : m ≤ z^s) :
    ∃ h, Lines m q s h ∧ z*(h*q) ≤ (z+800)*q^s := by
  let t := q.primeFactorsList.length
  have count : t ≤ 400 := r.number
  obtain ⟨h,line,bd⟩ := listLines sp en q.primeFactorsList (fun _ hp =>
    ⟨Nat.prime_of_mem_primeFactorsList hp,r.factors _ hp⟩)
  rw [Nat.prod_primeFactorsList r.positive.ne'] at line bd
  refine ⟨h,line,?_⟩
  have zp : 0 < z := by omega
  have mult := (shortProduct big count).trans (Nat.mul_le_mul_right (z^t)
    (show z+2*t ≤ z+800 by omega))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < z^t by positivity)
  change z^t*(h*q) ≤ (z+1)^t*q^s at bd
  linarith only [Nat.mul_le_mul_left z bd,Nat.mul_le_mul_right (q^s) mult]

theorem prepDyadic (sz : z=2^j) :
    prepBase j = 4*z^2 ∧ prepLength j = 4*z^2+3*z := by
  subst z
  have b : prepBase j = 4*(2^j)^2 := by
    unfold prepBase
    rw [show 2*j+2=j*2+2 by ring,pow_add,pow_mul]
    ring
  exact ⟨b,by rw [prepLength,b]⟩

theorem widthLoss (r : Rough z q) (big : 8192 ≤ z) (sz : z=2^j)
    (line : Lines (prepLength j) q s h) (bd : z*(h*q) ≤ (z+800)*q^s) :
    z*(prepLength j*((z^400-1)*h+1)) ≤ (z+1000)*prepBase j*q^s := by
  have zp : 0 < z := by omega
  have z4 : 0 < z^400 := by positivity
  have wh : (z^400-1)*h+1 ≤ h*z^400 := by
    have e := Nat.sub_add_cancel z4
    linarith only [Nat.mul_le_mul_right h e.le,line.pos]
  obtain ⟨b,m⟩ := prepDyadic sz
  have seed : z*prepLength j ≤ (z+1)*prepBase j := by rw [m,b];nlinarith
  have num : (z+1)*(z+3)*(z+800) ≤ (z+1000)*z^2 := by
    have e : 3203*z+2400 ≤ 195*z^2 := by nlinarith
    linarith only [e]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < z^2 by positivity)
  calc
    _ ≤ z^2*(z*(prepLength j*(h*z^400))) := by gcongr
    _ = (z*prepLength j)*(z*z^400)*(z*(h*q)) / q := by
      exact (Nat.div_eq_of_eq_mul_left r.positive (by ring)).symm
    _ ≤ (z+1)*prepBase j*((z+3)*q)*((z+800)*q^s)/q :=
      Nat.div_le_div_right (Nat.mul_le_mul (Nat.mul_le_mul seed r.lower) bd)
    _ = ((z+1)*(z+3)*(z+800))*(prepBase j*q^s) :=
      Nat.div_eq_of_eq_mul_left r.positive (by ring)
    _ ≤ _ := by linarith only [Nat.mul_le_mul_right (prepBase j*q^s) num]

end
end Astra.Hamming
