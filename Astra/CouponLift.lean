module

public import Astra.Coupon
public import Astra.PairLift
public import Astra.PrepCover

/-!
# Lifting an arbitrary exact-two code with open-neighborhood colors

In each changed block one free color can be chosen while the parity
is toggled. Two independent directions control the two extra checks.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Astra.Preparata
open scoped Classical
noncomputable section

variable {b n m u q s : ℕ} {K A G L : Type}

def blockParities (f : Fin m × Fin b ↪ Fin n) (x : Word n) : Word m :=
  fun i => parity (readBlock f x i)

theorem parityToggle (x : Word n) (i : Fin n) : parity (toggle x i) = parity x+1 := by
  simp [parity,toggle,unitColumn,sum_add_distrib]

theorem blockToggle (f : Fin m × Fin b ↪ Fin n) (x : Word n) (i : Fin m) (k : Fin b) :
    blockParities f (toggle x (f (i,k))) = toggle (blockParities f x) i := by
  funext j
  by_cases ne : j = i
  · subst j
    rw [toggleOn,blockParities,readAt,parityToggle]
    rfl
  · rw [toggleOff _ (Ne.symm ne),blockParities,readOff f x ne]
    rfl

variable [AddCommGroup A] [AddCommGroup G]

def checkColors (f : Fin m × Fin b ↪ Fin n) (c : Word b → A)
    (d : Fin m → A →+ G) (x : Word n) := ∑ i, d i (c (readBlock f x i))

theorem changeColor (f : Fin m × Fin b ↪ Fin n) {c : Word b → A} (seen : SeesAll c)
    (d : Fin m → A →+ G) (x : Word n) (i : Fin m) (a : A) :
    ∃ k, checkColors f c d (toggle x (f (i,k))) = checkColors f c d x + d i a := by
  obtain ⟨k,h⟩ := seen (readBlock f x i) (c (readBlock f x i)+a)
  exact ⟨k,changeSum f x i k (fun j w => d j (c w)) _ (by rw [h,map_add])⟩

omit [AddCommGroup A] in
theorem Coupon.product (first : Coupon m A) (second : Coupon b G) :
    Coupon (m*b) (A × G) := by
  obtain ⟨p,hp⟩ := first
  obtain ⟨c,hc⟩ := second
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin m × Fin b) (β:=Fin (m*b))
    (by simp)
  let d := fun _ : Fin m => AddMonoidHom.id G
  let g := checkColors f c d
  refine ⟨fun x => (p (blockParities f x),g x),?_⟩
  rintro x ⟨a,z⟩
  obtain ⟨i,pick⟩ := hp (blockParities f x) a
  obtain ⟨k,gain⟩ := changeColor f hc d x i (z-g x)
  refine ⟨f (i,k),Prod.ext ?_ ?_⟩
  · exact (congrArg p (blockToggle f x i k)).trans pick
  · exact gain.trans (add_sub_cancel _ _)

def SpanPairs (d : Fin m → A →+ G) : Prop :=
  ∀ i j, i ≠ j → ∀ z, ∃ a b, d i a + d j b = z

theorem pairMove (f : Fin m × Fin b ↪ Fin n) {c : Word b → A} (seen : SeesAll c)
    {d : Fin m → A →+ G} (span : SpanPairs d) (x : Word n)
    (i j : Fin m) (ne : i ≠ j) (z : G) :
    ∃ y, hammingDist x y = 2 ∧
      blockParities f y = toggle (toggle (blockParities f x) i) j ∧
      checkColors f c d y = z := by
  obtain ⟨a,b,sum⟩ := span i j ne (z-checkColors f c d x)
  obtain ⟨k,h⟩ := changeColor f seen d x i a
  obtain ⟨l,p⟩ := changeColor f seen d (toggle x (f (i,k))) j b
  have diff : f (i,k) ≠ f (j,l) := f.injective.ne (by simp [ne])
  exact ⟨_,distinctSteps x diff,by rw [blockToggle,blockToggle],
    by rw [p,h,add_assoc,sum,add_sub_cancel]⟩

theorem Exact.couponLift [Fintype G] {C : Finset (Word m)} (cov : Exact 2 C)
    (colors : Coupon b A) {d : Fin m → A →+ G} (span : SpanPairs d) (fit : m*b ≤ n) :
    ∃ D : Finset (Word n), Exact 2 D ∧ D.card*(2^m*Fintype.card G) ≤ 2^n*C.card := by
  obtain ⟨c,seen⟩ := colors
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin m × Fin b) (β:=Fin n)
    (by simpa using fit)
  let out := fun x => (blockParities f x,checkColors f c d x)
  obtain ⟨w,price⟩ := cheapShift out (C ×ˢ {0})
  rw [card_product,card_singleton,mul_one,Fintype.card_prod,wordCard,wordCard] at price
  refine ⟨univ.filter (fun x => out x-w ∈ C ×ˢ {0}),?_,?_⟩
  case refine_2 =>
    convert price using 3
    ext x; simp
  intro x
  obtain ⟨t,ht,U,sz,h⟩ := cov.unitSyndrome (blockParities f x-w.1) (notMem_empty _)
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp sz
  rw [sum_pair ne] at h
  obtain ⟨y,dist,p,v⟩ := pairMove f seen span x i j ne w.2
  refine ⟨y,mem_filter.mpr ⟨mem_univ _,?_⟩,dist⟩
  have e : blockParities f y-w.1=t := by
    rw [p,toggle,toggle,add_assoc,add_sub_right_comm,←h,add_assoc]
    have zero : ∀ a : Word m, a+a=0 := by
      intro a
      funext i
      exact CharTwo.add_self_eq_zero _
    rw [zero,add_zero]
  change (blockParities f y-w.1,checkColors f c d y-w.2) ∈ _
  rw [e,v,sub_self]
  exact mem_product.mpr ⟨ht,mem_singleton_self _⟩

variable [Field K] [Field L]

def slopeMap (a : K) : K →+ (K × K) where
  toFun x := (x,a*x)
  map_zero' := by simp
  map_add' x y := by simp [mul_add,Prod.mk_add_mk]

theorem slopeSpan (e : Fin m ↪ K) : SpanPairs (fun i => slopeMap (e i)) := by
  intro i j ne z
  exact directionSpan (a:=some (e i)) (b:=some (e j)) (fun h => ne (e.injective
    (Option.some.inj h))) z

def bothSlopes (a : K) (b : L) : (K × L) →+ (K × K) × (L × L) where
  toFun v := (slopeMap a v.1,slopeMap b v.2)
  map_zero' := by simp
  map_add' x y := by simp [Prod.mk_add_mk]

theorem bothSpan (e : Fin m ↪ K) (f : Fin m ↪ L) :
    SpanPairs (fun i => bothSlopes (e i) (f i)) := by
  rintro i j ne ⟨z,w⟩
  obtain ⟨a,b,h⟩ := slopeSpan e i j ne z
  obtain ⟨u,v,p⟩ := slopeSpan f i j ne w
  exact ⟨(a,u),(b,v),Prod.ext h p⟩

theorem Exact.doubleLift [Fintype K] [Fintype L] {C : Finset (Word m)} (cov : Exact 2 C)
    (first : Coupon s K) (second : Coupon b L) (small : m ≤ Fintype.card K)
    (enough : m ≤ Fintype.card L) (fit : m*(s*b) ≤ n) :
    ∃ D : Finset (Word n), Exact 2 D ∧
      D.card*(2^m*(Fintype.card K*Fintype.card L)^2) ≤ 2^n*C.card := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin m) (β:=K) (by simpa using small)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin m) (β:=L) (by simpa using enough)
  obtain ⟨D,c,h⟩ := cov.couponLift (first.product second) (bothSpan e f) fit
  refine ⟨D,c,?_⟩
  simp only [Fintype.card_prod] at h
  rw [mul_pow,sq,sq]
  exact h

end
end Astra.Hamming
