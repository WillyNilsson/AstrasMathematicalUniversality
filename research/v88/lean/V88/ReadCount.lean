import V88.ReadBasis

/-! A rank comparison from exact implications on a finite integer box.
The loss depends on the coordinate bound, not the matrix dimensions. -/
namespace V88.ReadRank
open Finset Matrix
noncomputable section

variable {R C J : Type} [Fintype J]

def act (M : Matrix R C ℤ) (e : J → C) (x : J → ℤ) (i : R) :=
  ∑ j, M i (e j) * x j

theorem sub_act (M : Matrix R C ℤ) (e : J → C) (x y : J → ℤ) (i : R) :
    act M e (x-y) i = act M e x i - act M e y i := by
  simp [act,mul_sub,sum_sub_distrib]

def digit {b : ℕ} (x : J → Fin (b+1)) (j : J) : ℤ := (x j).val

omit [Fintype J] in
theorem digit_bound {b : ℕ} (x y : J → Fin (b+1)) (j : J) :
    |(digit x-digit y) j| ≤ b := by
  simp only [Pi.sub_apply,digit,abs_le]
  have := (x j).isLt
  have := (y j).isLt
  omega

variable [Fintype R] [Fintype C]

theorem count (M D : Matrix R C ℤ) (b H : ℕ)
    (test : ∀ (T : Type) [Fintype T] (e : T → C), Function.Injective e →
      ∀ a : T → ℤ, (∀ j, |a j| ≤ b) → (∀ i, act M e a i = 0) →
      ∀ i, act D e a i = 0)
    (small : ∀ (T : Type) [Fintype T] (e : T → C), Function.Injective e →
      ∀ a : T → ℤ, (∀ j, |a j| ≤ b) → ∀ i, |act M e a i| ≤ H) :
    (b+1)^(liftQ D).rank ≤ (2*H+1)^(liftQ M).rank := by
  classical
  obtain ⟨T,_,e,inj,cols_eq,det⟩ := cols D
  obtain ⟨I,_,f,rows_eq,span⟩ := rows M
  have size (x : T → Fin (b+1)) (i : I) : act M e (digit x) (f i) ∈ Icc (-(H:ℤ)) H := by
    exact mem_Icc.mpr (abs_le.mp (small _ _ inj _ (fun j => by
      simp only [digit,abs_le]
      have := (x j).isLt
      omega) _))
  let code (x : T → Fin (b+1)) (i : I) : Icc (-(H:ℤ)) H := ⟨_,size x i⟩
  have one : Function.Injective code := by
    intro x y he
    have same : ∀ i, act M e (digit x-digit y) (f i) = 0 := by
      intro i
      rw [sub_act]
      exact sub_eq_zero.mpr (congrArg Subtype.val (congrFun he i))
    have z := det _ (test _ _ inj _ (digit_bound x y) (span T e _ same))
    funext j
    apply Fin.ext
    have t : (digit x-digit y) j = 0 := z j
    simp only [digit,Pi.sub_apply] at t
    omega
  have n : Fintype.card ↥(Icc (-(H:ℤ)) H) = 2*H+1 := by
    rw [Fintype.card_coe,Int.card_Icc]
    omega
  have h := Fintype.card_le_of_injective code one
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,n,rows_eq,cols_eq] at h
  exact h

end
end V88.ReadRank
