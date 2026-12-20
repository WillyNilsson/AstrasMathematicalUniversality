module

public import Astra.FaceIdentity

/-!
# The cost of concentrating the centers in one class

Choose m core positions of the n bits. A set H meets the m core
neighbors of each word exactly once. It may be different in every
slice on the remaining l = n-m bits. We count which words of H a
center can reach in two steps.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {n m l : ℕ} {I : Finset (Fin n)} {C H : Finset (Word n)}

def bit (H : Finset (Word n)) (x : Word n) : ℕ := if x ∈ H then 1 else 0
def stepsOn (I : Finset (Fin n)) (f : Word n → ℕ) (x : Word n) :=
  ∑ i ∈ I, f (toggle x i)

theorem stepsOn_eq (I : Finset (Fin n)) (f : Word n → ℕ) (x : Word n) :
    stepsOn I f x = ∑ i ∈ I, f (toggle x i) := rfl

def CoreClass (I : Finset (Fin n)) (H : Finset (Word n)) : Prop :=
  ∀ x, stepsOn I (bit H) x = 1

theorem CoreClass.order (h : CoreClass I H) : I.card*H.card = 2^n := by
  have v := sum_congr (s₁:=univ) rfl (fun x _ => h x)
  unfold stepsOn at v
  simp only [sum_const,card_univ,wordCard,smul_eq_mul,mul_one] at v
  rw [sum_comm] at v
  have each (i : Fin n) : ∑ x, bit H (toggle x i) = H.card := by
    calc
      _ = ∑ y, bit H y := Equiv.sum_comp (Equiv.addRight (unitColumn i)) (bit H)
      _ = _ := by simp [bit]
  simpa only [each,sum_const,smul_eq_mul] using v

theorem stepsOn_comm (I J : Finset (Fin n)) (f : Word n → ℕ) (x : Word n) :
    stepsOn I (stepsOn J f) x = stepsOn J (stepsOn I f) x := by
  simp only [stepsOn]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg f (togglesCommute x _ _)

theorem stepsOn_split (I : Finset (Fin n)) (f : Word n → ℕ) (x : Word n) :
    stepsOn univ f x = stepsOn I f x + stepsOn Iᶜ f x :=
  (sum_add_sum_compl I _).symm

theorem stepsOn_delta (x y : Word n) :
    stepsOn univ (fun z => if y=z then 1 else 0) x =
      if hammingDist x y = 1 then 1 else 0 := by
  have u := congrFun (cubeA_delta y) x
  simp only [cubeA,deltaCube,hammingDist_eq_zero] at u
  unfold stepsOn
  simp_rw [@eq_comm _ y]
  exact_mod_cast u

theorem twoReturn (x y : Word n) :
    stepsOn univ (stepsOn univ (fun z => if y=z then 1 else 0)) x =
      n*(if y=x then 1 else 0)+2*(if hammingDist y x=2 then 1 else 0) := by
  have e : stepsOn univ (stepsOn univ (fun z => if y=z then 1 else 0)) x =
      hits (· = 1) x y := by
    rw [stepsOn_eq]
    simp only [stepsOn_delta,hits,card_filter]
  rw [e,hits_count]
  simp only [←hammingDist_eq_zero (x:=y) (y:=x), hammingDist_comm y x]
  generalize hammingDist x y = a
  by_cases h : a ≤ 2
  · interval_cases a <;> simp
  · simp [show a-1 ≠ 1 by omega,show a ≠ 0 by omega,show a ≠ 2 by omega]

theorem twoOn (x : Word n) (H : Finset (Word n)) :
    stepsOn univ (stepsOn univ (bit H)) x =
      n*bit H x+2*(H ∩ twoSphere x).card := by
  have e : bit H = fun z => ∑ y ∈ H, if y=z then 1 else 0 := by
    funext z;simp [bit]
  have sum : stepsOn univ (stepsOn univ (bit H)) x =
      ∑ y ∈ H, stepsOn univ (stepsOn univ (fun z => if y=z then 1 else 0)) x := by
    rw [e]
    simp only [stepsOn]
    rw [sum_comm (s:=H)]
    exact sum_congr rfl fun _ _ => sum_comm
  have f : H ∩ twoSphere x = H.filter (fun y => hammingDist y x=2) := by ext;simp [twoSphere]
  rw [sum,f,card_filter]
  simp only [twoReturn,sum_add_distrib,←mul_sum]
  simp [bit]

theorem tailReturn (x : Word n) (H : Finset (Word n)) :
    stepsOn I (stepsOn I (bit H)) x + I.card ≤ I.card*bit H x + I.card*I.card := by
  have one (i) (hi : i ∈ I) : stepsOn I (bit H) (toggle x i)+1 ≤ bit H x + I.card := by
    have low : (∑ j ∈ I.erase i,bit H (toggle (toggle x i) j)) ≤ (I.erase i).card := by
      exact (sum_le_sum (g:=fun _ => 1) (fun _ _ => by unfold bit;split <;> omega)).trans_eq (by simp)
    rw [stepsOn,←sum_erase_add _ _ hi,toggleTwice]
    have h := card_erase_add_one hi
    omega
  have u := sum_le_sum one
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at u
  rw [mul_one,mul_add] at u
  exact u

theorem CoreClass.localBound (h : CoreClass I H) (x : Word n) :
    2*(H ∩ twoSphere x).card + I.card*bit H x ≤ I.card + Iᶜ.card*(Iᶜ.card+1) := by
  have split : n=I.card+Iᶜ.card := by simp
  have hh (t) := h t
  have e : stepsOn univ (stepsOn univ (bit H)) x =
      I.card+Iᶜ.card+Iᶜ.card+stepsOn Iᶜ (stepsOn Iᶜ (bit H)) x := by
    have a (J : Finset (Fin n)) : stepsOn J (stepsOn univ (bit H)) x =
        J.card+stepsOn J (stepsOn Iᶜ (bit H)) x := by
      rw [stepsOn_eq,stepsOn_eq J (stepsOn Iᶜ _)]
      simp_rw [stepsOn_split I (bit H),hh]
      simp [sum_add_distrib]
    rw [stepsOn_split I,a,a,stepsOn_comm I Iᶜ]
    have eq : stepsOn Iᶜ (stepsOn I (bit H)) x = Iᶜ.card := by
      rw [stepsOn_eq];simp [hh]
    rw [eq];omega
  rw [twoOn] at e
  have count := congrArg (fun t => t*bit H x) split
  linarith only [e,count,tailReturn (I:=Iᶜ) x H]

theorem CoreClass.concentration (h : CoreClass I H) (cov : Exact 2 C) :
    2*2^n + I.card^2*(C ∩ H).card ≤
      I.card*(I.card+Iᶜ.card*(Iᶜ.card+1))*C.card := by
  have sub : H ⊆ C.biUnion (fun x => H ∩ twoSphere x) := by
    intro x hx
    obtain ⟨y,hy,d⟩ := cov x
    exact mem_biUnion.mpr ⟨y,hy,mem_inter.mpr ⟨hx,mem_filter.mpr ⟨mem_univ _,d⟩⟩⟩
  have u := (card_le_card sub).trans card_biUnion_le
  have d := sum_le_sum (s:=C) (fun x _ => h.localBound x)
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_const,smul_eq_mul] at d
  have v : ∑ x ∈ C, bit H x = (C ∩ H).card := by
    have e : C ∩ H = C.filter (· ∈ H) := by ext;simp
    rw [e,card_filter];rfl
  rw [v] at d
  rw [←h.order]
  linarith only [Nat.mul_le_mul_left I.card u,Nat.mul_le_mul_left I.card d]

/-- At the usual two-coset price a repair using only one core class in
each slice necessarily uses at least the positive root of l(l+1) ≥ m. -/
theorem CoreClass.repairLower (h : CoreClass I H) (cov : Exact 2 C) (sub : C ⊆ H)
    (price : C.card*I.card^2 ≤ 2*2^n) : I.card ≤ Iᶜ.card*(Iᶜ.card+1) := by
  have conc := h.concentration cov
  rw [inter_eq_left.mpr sub] at conc
  have p := h.order
  have mp : 0 < I.card := Nat.pos_of_ne_zero (fun e => by
    rw [e,zero_mul] at p
    exact (by positivity : 0 < 2^n).ne p)
  obtain ⟨x,hx,_⟩ := cov 0
  have cp := card_pos.mpr (show C.Nonempty from ⟨x,hx⟩)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < I.card*C.card by positivity)
  linarith only [conc,price]

theorem CoreClass.repair1024 (h : CoreClass I H) (cov : Exact 2 C) (sub : C ⊆ H)
    (size : I.card = 1024) (price : C.card*1024^2 ≤ 2*2^n) : 32 ≤ Iᶜ.card := by
  have e := h.repairLower cov sub (by rw [size];exact price)
  rw [size] at e
  by_contra! a
  exact absurd (e.trans (Nat.mul_le_mul (show Iᶜ.card ≤ 31 by omega)
    (show Iᶜ.card+1 ≤ 32 by omega))) (by decide)

end
end Astra.Hamming
