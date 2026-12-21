module

public import Astra.Carry

/-!
# Lifting a partition rather than one cover

The parity coloring chooses the two blocks. Their two new colors can
prescribe an arbitrary check value. Thus every pair of labels appears
from every input at exact distance two. The argument for the small
cover uses the average size of a class, without an equal-size claim.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {b n m u q s z p h t v w j a B g r : ℕ} {K A G Y : Type}

theorem TwoColors.couponLift [AddCommGroup A] [AddCommGroup G]
    (base : TwoColors m K) (colors : Coupon b A)
    {d : Fin m → A →+ G} (span : SpanPairs d) (fit : m*b ≤ n) :
    TwoColors n (K × G) := by
  obtain ⟨p,hp⟩ := base
  obtain ⟨c,seen⟩ := colors
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin m × Fin b) (β:=Fin n)
    (by simpa using fit)
  refine ⟨fun x => (p (blockParities f x),checkColors f c d x),?_⟩
  rintro x ⟨a,z⟩
  obtain ⟨u,dist,hit⟩ := hp (blockParities f x) a
  obtain ⟨i,j,ne,e⟩ := twoToggles dist
  obtain ⟨y,h,par,check⟩ := pairMove f seen span x i j ne z
  exact ⟨y,h,Prod.ext ((congrArg p (par.trans e)).trans hit) check⟩

def PartitionSize (n B : ℕ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y), TwoColors n Y ∧ 2 * Fintype.card Y = B^2

theorem TwoColors.partition [Fintype K] (base : TwoColors m K)
    (eq : 2*Fintype.card K = B^2) : PartitionSize m B :=
  ⟨_,inferInstance,base,eq⟩

theorem seedSize (base : TwoColors m (Word (4*j+3))) : PartitionSize m (prepBase j) := by
  apply base.partition
  rw [wordCard,prepBase,←pow_succ',←pow_mul]
  congr 1
  omega

theorem PartitionSize.lift [AddCommGroup A] [AddCommGroup G] [Fintype G]
    (base : PartitionSize m B) (colors : Coupon b A)
    {d : Fin m → A →+ G} (span : SpanPairs d) (fit : m*b ≤ n)
    (ord : Fintype.card G = r^2) : PartitionSize n (B*r) := by
  obtain ⟨K,_,p,cp⟩ := base
  apply (p.couponLift colors span fit).partition
  rw [Fintype.card_prod,←mul_assoc,cp,ord,mul_pow]

theorem PartitionSize.byLines (base : PartitionSize m B) (src : Supply w t)
    (line : Lines m r 1 h) (size : r ≤ t) (fit : m*w ≤ n) :
    PartitionSize n (B*r) := by
  obtain ⟨F,_,ct,c⟩ := src
  obtain ⟨P,A,G,_,_,_,_,_,_,_,ca,cg,_,f,span⟩ := line
  simp only [pow_one] at ca cg
  have colors := c.map (A:=A) (by rw [ct,ca];exact size)
  exact base.lift colors span fit cg

theorem TwoColors.small [Fintype Y] (col : TwoColors n Y) :
    ∃ C : Finset (Word n), Exact 2 C ∧ C.card*Fintype.card Y ≤ 2^n := by
  obtain ⟨p,hp⟩ := col
  let _ : Nonempty Y := ⟨p 0⟩
  let c := fun w : Y => univ.filter (fun x => p x = w)
  have tot : ∑ w, (c w).card = 2^n := by
    simp only [c,card_filter]
    rw [sum_comm]
    simp
  have avg : ∑ w, (c w).card * Fintype.card Y ≤ ∑ _w : Y, 2^n := by
    rw [←sum_mul,tot,sum_const,card_univ,smul_eq_mul,mul_comm]
  obtain ⟨w,_,hw⟩ := exists_le_of_sum_le univ_nonempty avg
  refine ⟨c w,?_,hw⟩
  intro x
  obtain ⟨y,d,cl⟩ := hp x w
  exact ⟨y,mem_filter.mpr ⟨mem_univ _,cl⟩,d⟩

theorem PartitionSize.small (h : PartitionSize n B) :
    ∃ C : Finset (Word n), Exact 2 C ∧ C.card*B^2 ≤ 2*2^n := by
  obtain ⟨Y,_,col,eq⟩ := h
  obtain ⟨C,cov,x⟩ := col.small
  exact ⟨C,cov,by rw [←eq];linarith only [x]⟩

theorem PartitionSize.pos (h : PartitionSize n B) : 0 < B := by
  obtain ⟨Y,_,⟨f,_⟩,eq⟩ := h
  have : Nonempty Y := ⟨f 0⟩
  have p := Fintype.card_pos (α:=Y)
  by_contra! no
  rw [show B=0 by omega] at eq
  norm_num at eq

theorem TwoColors.upper [Fintype Y] (col : TwoColors n Y) :
    Fintype.card Y ≤ n.choose 2 := by
  obtain ⟨C,cov,h⟩ := col.small
  have p : 0 < C.card := by
    obtain ⟨y,hy,_⟩ := cov 0
    exact card_pos.mpr ⟨y,hy⟩
  exact Nat.le_of_mul_le_mul_left (h.trans (exactLower cov)) p

end
end Astra.Hamming
