module

public import Astra.Suffix

/-!
# Rigidity at the overlap bound

At equality each center has only one partner at distance two. The
unions of the two spheres partition the cube, with multiplicity two
when the pairs are counted in both directions.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {C : Finset (Word n)} {x y z w : Word n}

def Tight (C : Finset (Word n)) : Prop :=
  Exact 2 C ∧ volume (n-2) 2 * C.card = 2^n

theorem Tight.uniquePrice (h : Tight C) (np : 2 ≤ n) (hy : y ∈ C) :
    (uniquePart C y).card + 2*(n-2) = n.choose 2 := by
  refine eq_of_le_of_not_lt (uniqueBound h.1 hy) ?_
  intro bad
  have bound := sum_le_sum (s:=univ) (fun x _ => twoCredits h.1 x)
  rw [sum_const,card_univ,wordCard,smul_eq_mul,sum_add_distrib,incidenceSum twoSphere,
    incidenceSum (uniquePart C)] at bound
  have sci (u : Word n) (_ : u ∈ C) : (twoSphere u).card ≤ n.choose 2 := sphereCap u 2
  have sc := sum_le_sum sci
  have tight := sum_lt_sum (s:=C) (fun u hu => uniqueBound h.1 hu) ⟨y,hy,bad⟩
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at tight
  rw [sum_const,smul_eq_mul] at sc
  linarith only [bound,sc,tight,h.2,congrArg (fun k : ℕ => k*C.card) (twoVolume np)]

theorem Tight.noThird (h : Tight C) (np : 2 ≤ n) (hy : y ∈ C) (hz : z ∈ C)
    (d : hammingDist y z = 2) (hx : x ∈ twoSphere y) (miss : x ∉ twoSphere z) :
    x ∈ uniquePart C y := by
  have ne : z ≠ y := by rintro rfl;simp at d
  have dis : Disjoint (uniquePart C y) (twoSphere y ∩ twoSphere z) := by
    apply disjoint_left.mpr
    intro a t g
    exact ne ((mem_filter.mp t).2 z hz (mem_inter.mp g).2)
  have eq : uniquePart C y ∪ (twoSphere y ∩ twoSphere z) = twoSphere y := by
    apply eq_of_subset_of_card_le (union_subset (filter_subset _ _) inter_subset_left)
    change (twoSphere y).card ≤ (uniquePart C y ∪ (twoSphere y ∩ twoSphere z)).card
    rw [card_union_of_disjoint dis]
    exact (sphereCap y 2).trans ((h.uniquePrice np hy).symm.le.trans
      (Nat.add_le_add_left (overlapCount d) _))
  rw [←eq] at hx
  exact (mem_union.mp hx).resolve_right (fun g => miss (mem_inter.mp g).2)

theorem Tight.oneMate (h : Tight C) (np : 5 ≤ n) (hy : y ∈ C) (hz : z ∈ C) (hw : w ∈ C)
    (d : hammingDist y z = 2) (t : hammingDist y w = 2) : z = w := by
  by_contra ne
  let A := difference z y
  let B := difference w y
  have a : A.card=2 := d
  have b : B.card=2 := t
  have ns : ¬B ⊆ A := by
    intro sub
    have e : difference y z = difference y w := by
      have g := (eq_of_subset_of_card_le sub (by omega)).symm
      ext k
      simpa [A,B,difference,ne_comm] using congrArg (fun F : Finset (Fin n) => k ∈ F) g
    exact ne (differenceInj y e)
  obtain ⟨i,hi,miss⟩ := not_subset.mp ns
  have small : (A ∪ B).card < (univ : Finset (Fin n)).card := by
    rw [card_univ,Fintype.card_fin];have := card_union_le A B;omega
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card small
  have ij : i ≠ j := by rintro rfl;exact hj (mem_union_right _ hi)
  have same (u : Word n) (k : Fin n) (h : k ∉ difference u y) : y k = u k :=
    by_contra fun neq => h (mem_filter.mpr ⟨mem_univ _,neq⟩)
  have zi : y i = z i := same z i miss
  have wi : y i ≠ w i := (mem_filter.mp hi).2
  have zj : toggle y i j = z j := by
    rw [toggle,Pi.add_apply,unitColumn,ite_eq_right ij,add_zero]
    exact same z j fun f => hj (mem_union_left _ f)
  have wj : toggle y i j = w j := by
    rw [toggle,Pi.add_apply,unitColumn,ite_eq_right ij,add_zero]
    exact same w j fun f => hj (mem_union_right _ f)
  let x := toggle (toggle y i) j
  have z1 := toggleDistance y z i
  have z2 := toggleDistance (toggle y i) z j
  have w1 := toggleDistance y w i
  have w2 := toggleDistance (toggle y i) w j
  have y1 := toggleDistance y y i
  simp [zi,d] at z1
  simp [zj,z1] at z2
  simp [wi,t] at w1
  simp [wj] at w2
  simp at y1
  have p : x ∈ twoSphere y := by
    have orig := toggleDistance (toggle y i) y j
    have eq : toggle y i j = y j := by simp [toggle,unitColumn,ij]
    simp [eq,y1] at orig
    exact mem_filter.mpr ⟨mem_univ _,orig⟩
  have q : x ∈ twoSphere w := mem_filter.mpr ⟨mem_univ _,by unfold x;omega⟩
  have r : x ∉ twoSphere z := fun hx => by
    have dx : hammingDist (toggle (toggle y i) j) z=2 := (mem_filter.mp hx).2
    omega
  have we := (mem_filter.mp (h.noThird (by omega) hy hz d p r)).2 w hw q
  rw [we,hammingDist_self] at t
  contradiction

def paired (y z : Word n) := twoSphere y ∪ twoSphere z

theorem pairedCap (np : 2 ≤ n) (d : hammingDist y z=2) :
    (paired y z).card ≤ 2*volume (n-2) 2 := by
  have left : (twoSphere y).card ≤ n.choose 2 := sphereCap y 2
  have right : (twoSphere z).card ≤ n.choose 2 := sphereCap z 2
  unfold paired
  have h := card_union_add_card_inter (twoSphere y) (twoSphere z)
  have k := overlapCount d
  have v := twoVolume np
  omega

theorem Tight.partition (h : Tight C) (np : 5 ≤ n) {p : Word n → Word n}
    (mem : ∀ u, p u ∈ C) (dist : ∀ u, hammingDist u (p u)=2) (x : Word n) :
    (C.filter fun y => x ∈ paired y (p y)).card = 2 := by
  let hit := fun u => (C.filter fun y => u ∈ paired y (p y)).card
  have lo (u : Word n) : 2 ≤ hit u := by
    let y := p u
    have inv : p (p y) = y := h.oneMate np (mem y) (mem (p y)) (mem u)
      (dist (p y)) (by rw [hammingDist_comm];exact dist y)
    have ne : y ≠ p y := by
      intro contra
      have g := dist y
      rw [←contra,hammingDist_self] at g
      contradiction
    have direct : u ∈ twoSphere y := mem_filter.mpr ⟨mem_univ _,dist u⟩
    have sub : {y,p y} ⊆ C.filter (fun t => u ∈ paired t (p t)) := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact mem_filter.mpr ⟨mem u,mem_union_left _ direct⟩
      · exact mem_filter.mpr ⟨mem y,mem_union_right _ (inv.symm ▸ direct)⟩
    exact (card_pair ne).symm.le.trans (card_le_card sub)
  refine le_antisymm ?_ (lo x)
  by_contra! hbig
  have more := sum_lt_sum (s:=univ) (fun u _ => lo u) ⟨x,mem_univ _,hbig⟩
  unfold hit at more
  rw [sum_const,card_univ,wordCard,smul_eq_mul,incidenceSum (fun y => paired y (p y))] at more
  have cap := more.trans_le (sum_le_sum (fun y _ => pairedCap (by omega) (dist y)))
  rw [sum_const,smul_eq_mul] at cap
  linarith only [cap,h.2]

end
end Astra.Hamming
