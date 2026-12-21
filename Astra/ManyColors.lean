module

public import Astra.Partition

/-!
# Lifting exact-distance partitions at arbitrary radius

Select the blocks with a base coloring of their parities. The colors
inside those blocks can be chosen independently, allowing r extra
checks to be prescribed at the same time.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Astra.Preparata
open scoped Classical
noncomputable section

variable {m n r b w t u v q h k a : ℕ} {Y A G I : Type}

def SphereColors (n r : ℕ) (Y : Type) : Prop :=
  ∃ p : Word n → Y, ∀ x a, ∃ y, hammingDist x y=r ∧ p y=a

theorem singleTarget [Fintype I] [AddCommGroup Y] [Module (ZMod 2) Y] {w : I → Y}
    (gen : Generates r w {0} ∅) (fit : Fintype.card I ≤ m) : SphereColors m r Y := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=I) (β:=Fin m)
    (by simpa using fit)
  let d := Function.extend f w (fun _ => 0)
  refine ⟨syndrome d,?_⟩
  intro x a
  obtain ⟨p,hp,S,sz,sum⟩ := gen (syndrome d x-a) (notMem_empty _)
  rw [mem_singleton.mp hp,zero_add] at sum
  obtain ⟨y,dist,hy⟩ := flip d (S.map f) x
  refine ⟨y,by rw [dist,card_map,sz],?_⟩
  rw [hy,sum_map]
  simp only [d,f.injective.extend_apply,sum,sub_sub_cancel]

theorem SphereColors.small [Fintype Y] (col : SphereColors n r Y) :
    ∃ C : Finset (Word n), Exact r C ∧ C.card*Fintype.card Y ≤ 2^n := by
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

theorem changeBlocks (f : Fin m × Fin b ↪ Fin n) (x : Word n)
    (S : Finset (Fin m)) (p : Fin m → Fin b) :
    ∃ y, hammingDist x y=S.card ∧ ∀ i, readBlock f y i =
      if i ∈ S then toggle (readBlock f x i) (p i) else readBlock f x i := by
  let e : Fin m ↪ Fin n :=
    ⟨fun i => f (i,p i),fun _ _ h => congrArg Prod.fst (f.injective h)⟩
  let y : Word n := fun j => if j ∈ S.map e then x j+1 else x j
  refine ⟨y,?_,?_⟩
  · have h : (univ.filter fun j => x j ≠ y j)=S.map e := by
      ext j
      by_cases hj : j ∈ S.map e <;> simp [y,hj,-mem_map]
    rw [hammingDist,h,card_map]
  intro i
  funext k
  have mem : f (i,k) ∈ S.map e ↔ i ∈ S ∧ p i = k := by
    rw [mem_map]
    constructor
    · rintro ⟨j,hj,h⟩
      change f (j,p j) = f (i,k) at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (f.injective h)
      exact ⟨hj,rfl⟩
    · rintro ⟨hi,rfl⟩
      exact ⟨i,hi,rfl⟩
  by_cases h : i ∈ S <;> by_cases he : p i = k <;>
    simp [readBlock,y,toggle,unitColumn,h,he,mem,-mem_map]

variable [AddCommGroup A] [AddCommGroup G]

def Spans (r : ℕ) (d : Fin m → A →+ G) : Prop :=
  ∀ S : Finset (Fin m), S.card=r → ∀ g, ∃ p : Fin m → A, ∑ i ∈ S, d i (p i) = g

theorem prescribe (f : Fin m × Fin b ↪ Fin n) {c : Word b → A} (seen : SeesAll c)
    {d : Fin m → A →+ G} (span : Spans r d) (x : Word n)
    (target : Word m) (dist : hammingDist (blockParities f x) target=r) (g : G) :
    ∃ y, hammingDist x y=r ∧ blockParities f y=target ∧ checkColors f c d y=g := by
  let S := univ.filter (fun i => blockParities f x i ≠ target i)
  obtain ⟨p,gain⟩ := span S dist (g-checkColors f c d x)
  choose k hit using fun i => seen (readBlock f x i) (c (readBlock f x i)+p i)
  obtain ⟨y,len,obs⟩ := changeBlocks f x S k
  refine ⟨y,len.trans dist,?_,?_⟩
  · funext i
    change parity (readBlock f y i) = _
    rw [obs]
    by_cases h : blockParities f x i=target i
    · rw [ite_eq_right (show i ∉ S from fun z => (mem_filter.mp z).2 h)]
      exact h
    · rw [ite_eq_left (show i ∈ S from mem_filter.mpr ⟨mem_univ _,h⟩),parityToggle]
      exact (by decide : ∀ a b : ZMod 2, a ≠ b → a+1=b) (blockParities f x i) (target i) h
  have sum : checkColors f c d y = checkColors f c d x + ∑ i ∈ S, d i (p i) := by
    rw [checkColors,checkColors,show S=univ.filter (· ∈ S) by simp,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [obs]
    by_cases h : i ∈ S
    · rw [ite_eq_left h,ite_eq_left h,hit,map_add]
    · rw [ite_eq_right h,ite_eq_right h,add_zero]
  rw [sum,gain,add_sub_cancel]

theorem SphereColors.lift (base : SphereColors m r Y) (col : Coupon b A)
    {d : Fin m → A →+ G} (span : Spans r d) (fit : m*b ≤ n) : SphereColors n r (Y × G) := by
  obtain ⟨p,hp⟩ := base
  obtain ⟨c,seen⟩ := col
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin m × Fin b) (β:=Fin n)
    (by simpa using fit)
  refine ⟨fun x => (p (blockParities f x),checkColors f c d x),?_⟩
  rintro x ⟨a,g⟩
  obtain ⟨v,hv,hit⟩ := hp (blockParities f x) a
  obtain ⟨y,len,par,check⟩ := prescribe f seen span x v hv g
  exact ⟨y,len,Prod.ext ((congrArg p par).trans hit) check⟩

end
end Astra.Hamming
