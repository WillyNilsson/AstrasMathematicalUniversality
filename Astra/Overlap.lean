module

public import Astra.Barrier

/-!
# An unconditional lower bound on every exact sphere cover of radius two

Every center must have a second center at distance two. Their common
neighbors force repeated coverage, including at lengths where open
neighborhood rounding gives nothing.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {C : Finset (Word n)}

def twoSphere (y : Word n) := univ.filter (fun x => hammingDist x y = 2)

def crossFlip (y : Word n) (p : Fin n × Fin n) := toggle (toggle y p.1) p.2

theorem crossFlip_changed (y : Word n) (p : Fin n × Fin n) (i : Fin n)
    (ne : p.1 ≠ p.2) : crossFlip y p i ≠ y i ↔ i = p.1 ∨ i = p.2 := by
  by_cases a : p.1 = i
  · subst i
    simp [crossFlip,toggle,unitColumn,ne.symm]
  by_cases b : p.2 = i
  · subst i
    simp [crossFlip,toggle,unitColumn,ne]
  · simp [crossFlip,toggle,unitColumn,a,b,Ne.symm a,Ne.symm b]

theorem overlapCount {y z : Word n} (d : hammingDist y z = 2) :
    2*(n-2) ≤ (twoSphere y ∩ twoSphere z).card := by
  let A := difference z y
  have sz : A.card = 2 := d
  have card : (A ×ˢ Aᶜ).card = 2*(n-2) := by
    rw [card_product,card_compl,sz,Fintype.card_fin]
  have info : ∀ p ∈ A ×ˢ Aᶜ, (y p.1 ≠ z p.1) ∧ y p.2 = z p.2 ∧ p.1 ≠ p.2 := by
    intro p hp
    obtain ⟨left,right⟩ := mem_product.mp hp
    have right' : p.2 ∉ A := mem_compl.mp right
    refine ⟨(mem_filter.mp left).2,?_,fun e => right' (e ▸ left)⟩
    exact of_not_not fun h => right' (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [←card]
  apply card_le_card_of_injOn (crossFlip y)
  · intro p hp
    obtain ⟨left,right,ne⟩ := info p hp
    have eq : toggle y p.1 p.2 = y p.2 := by simp [toggle,unitColumn,ne]
    have a := toggleDistance y y p.1
    have b := toggleDistance (toggle y p.1) y p.2
    have c := toggleDistance y z p.1
    have e := toggleDistance (toggle y p.1) z p.2
    simp only [hammingDist_self,eq,ne_eq,not_true_eq_false,ite_false] at a b
    simp [left,d] at c
    simp [eq,right] at e
    unfold crossFlip
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  · intro p hp t ht same
    obtain ⟨a,b,c⟩ := info p hp
    obtain ⟨d,e,f⟩ := info t ht
    have test (i) := (crossFlip_changed y p i c).symm.trans
      ((by rw [same] : crossFlip y p i ≠ y i ↔ crossFlip y t i ≠ y i).trans
        (crossFlip_changed y t i f))
    apply Prod.ext
    · exact ((test p.1).mp (Or.inl rfl)).resolve_right fun he => a (he.symm ▸ e)
    · exact ((test p.2).mp (Or.inr rfl)).resolve_left fun he => d (he ▸ b)

def uniquePart (C : Finset (Word n)) (y : Word n) :=
  (twoSphere y).filter (fun x => ∀ z ∈ C, x ∈ twoSphere z → z = y)

theorem uniqueBound (cov : Exact 2 C) {y : Word n} (hy : y ∈ C) :
    (uniquePart C y).card + 2*(n-2) ≤ n.choose 2 := by
  obtain ⟨z,hz,d⟩ := cov y
  have ne : z ≠ y := by rintro rfl;simp at d
  have dis : Disjoint (uniquePart C y) (twoSphere y ∩ twoSphere z) := by
    apply disjoint_left.mpr
    intro x h g
    exact ne ((mem_filter.mp h).2 z hz (mem_inter.mp g).2)
  apply (Nat.add_le_add_left (overlapCount d) _).trans
  rw [←card_union_of_disjoint dis]
  exact (card_le_card (union_subset (filter_subset _ _) inter_subset_left)).trans (sphereCap y 2)

theorem twoCredits (cov : Exact 2 C) (x : Word n) :
    2 ≤ (C.filter fun y => x ∈ twoSphere y).card + (C.filter fun y => x ∈ uniquePart C y).card := by
  obtain ⟨y,hy,d⟩ := cov x
  have hit : x ∈ twoSphere y := mem_filter.mpr ⟨mem_univ _,d⟩
  let S := C.filter fun y => x ∈ twoSphere y
  have h : y ∈ S := mem_filter.mpr ⟨hy,hit⟩
  by_cases single : ∀ z ∈ C, x ∈ twoSphere z → z = y
  · have one : 1 ≤ S.card := card_pos.mpr ⟨y,h⟩
    exact Nat.add_le_add one (show 1 ≤ (C.filter fun a => x ∈ uniquePart C a).card from
      card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,mem_filter.mpr ⟨hit,single⟩⟩⟩)
  · push Not at single
    obtain ⟨z,hz,member,diff⟩ := single
    have h2 : z ∈ S := mem_filter.mpr ⟨hz,member⟩
    have sub : {z,y} ⊆ S := by
      intro i hi
      rcases mem_insert.mp hi with rfl|e
      · exact h2
      · exact (mem_singleton.mp e).symm ▸ h
    have ct := card_le_card sub
    rw [card_pair diff] at ct
    exact ct.trans (Nat.le_add_right _ _)

theorem incidenceSum (S : Word n → Finset (Word n)) :
    (∑ x, (C.filter fun y => x ∈ S y).card) = ∑ y ∈ C, (S y).card := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [←card_filter]
  simp

/-- Uniform at all lengths. The right coefficient is also the volume
of an ordinary radius-two ball after deleting two coordinates. -/
theorem exactTwoOverlap (cov : Exact 2 C) :
    2^n + (n-2)*C.card ≤ n.choose 2*C.card := by
  have bound := sum_le_sum (s:=univ) (fun x _ => twoCredits cov x)
  rw [sum_const,card_univ,wordCard,smul_eq_mul,sum_add_distrib,incidenceSum twoSphere,
    incidenceSum (uniquePart C)] at bound
  have one (y) (hy : y ∈ C) :
      (twoSphere y).card + (uniquePart C y).card + 2*(n-2) ≤ 2*n.choose 2 := by
    have cap : (twoSphere y).card ≤ n.choose 2 := sphereCap y 2
    have loss := uniqueBound cov hy
    omega
  have upper := sum_le_sum one
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at upper
  linarith

theorem twoVolume (np : 2 ≤ n) : n.choose 2 = volume (n-2) 2 + (n-2) := by
  obtain ⟨k,ek⟩ := Nat.exists_eq_add_of_le np
  rw [add_comm] at ek
  subst n
  rw [Nat.add_sub_cancel,volume,sum_range_succ,sum_range_succ,sum_range_one,
    Nat.choose_succ_succ',Nat.choose_succ_succ' k 1,Nat.choose_one_right,Nat.choose_one_right]
  simp
  omega

theorem exactTwoVolumeFloor (cov : Exact 2 C) (np : 2 ≤ n) :
    2^n ≤ volume (n-2) 2 * C.card := by
  have h := exactTwoOverlap cov
  rw [twoVolume np,add_mul] at h
  omega

theorem exactTwoUniform (np : 4 ≤ n) : 1 + 2/(n:ℝ) ≤ exactDensity 2 n := by
  obtain ⟨C,cov,sz⟩ := minimum_attained (exactUniv (show 2 ≤ n by omega))
  have h := exactTwoOverlap cov
  rw [sz] at h
  have e : 2*n.choose 2 ≤ (n+2)*(n-2) := by
    have hh := Nat.choose_succ_right_eq n 1
    rw [Nat.choose_one_right] at hh
    have hn : n-1 = n-2+1 := by omega
    rw [hn] at hh
    change n.choose 2 * 2 = _ at hh
    linarith only [hh,show n ≤ 2*(n-2) by omega]
  let c := minimumSize n (Exact 2)
  have bound : (n+2)*2^n ≤ n*n.choose 2*c := by
    have ht := Nat.mul_le_mul_left (n+2) h
    have step := Nat.mul_le_mul_right c e
    unfold c at step ⊢
    linarith
  have real : ((n:ℝ)+2)*2^n ≤ n*(n.choose 2:ℝ)*(minimumSize n (Exact 2):ℝ) :=
    by exact_mod_cast bound
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [exactDensity]
  field_simp
  linarith only [real]

end
end Astra.Hamming
