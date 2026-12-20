module

public import Astra.Rigidity

/-!
# An integral eigenvalue test on the binary cube

The bit toggles commute and square to the identity. Successively
taking a sum with a toggle, or keeping an anti-invariant function,
produces an integral adjacency eigenvalue without a Fourier library.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ}

def cubeA (f : Word n → ℤ) (x : Word n) := ∑ i, f (toggle x i)

def cubeP (f : Word n → ℤ) (x : Word n) :=
  cubeA (cubeA f) x - 2*cubeA f x + (4-(n:ℤ))*f x

def rotate (i : Fin n) (f : Word n → ℤ) := fun x => f (toggle x i)

theorem togglesCommute (x : Word n) (i j : Fin n) :
    toggle (toggle x i) j = toggle (toggle x j) i := by
  unfold toggle;rw [add_right_comm]

theorem toggleTwice (x : Word n) (i : Fin n) : toggle (toggle x i) i = x := by
  funext t
  simp only [toggle,Pi.add_apply,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem cubeA_add (f g : Word n → ℤ) : cubeA (f+g) = cubeA f + cubeA g := by
  funext x;simp [cubeA,sum_add_distrib]

theorem cubeP_add (f g : Word n → ℤ) : cubeP (f+g) = cubeP f + cubeP g := by
  funext x
  simp only [cubeP,cubeA_add,Pi.add_apply]
  ring

theorem cubeA_rotate (i : Fin n) (f : Word n → ℤ) :
    cubeA (rotate i f) = rotate i (cubeA f) := by
  funext x
  apply sum_congr rfl
  intro j _
  exact congrArg f (togglesCommute x _ _)

theorem cubeP_rotate (i : Fin n) (f : Word n → ℤ) :
    cubeP (rotate i f) = rotate i (cubeP f) := by
  funext x
  simp only [cubeP,cubeA_rotate]
  rfl

theorem integralEigen (f : Word n → ℤ) (nz : f ≠ 0) (ker : cubeP f = 0)
    (s : Finset (Fin n)) :
    ∃ (g : Word n → ℤ) (r : ℤ), g ≠ 0 ∧ cubeP g = 0 ∧
      ∀ x, (∑ i ∈ s, g (toggle x i)) = r*g x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨f,0,nz,ker,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g,r,gn,gk,gs⟩ := ih
    by_cases zero : g + rotate i g = 0
    · refine ⟨g,r-1,gn,gk,?_⟩
      intro x
      have e : g x + g (toggle x i)=0 := congrFun zero x
      rw [sum_insert hi,gs]
      linarith only [e]
    let h := g + rotate i g
    have hh : cubeP h = 0 := by
      rw [show h=g+rotate i g from rfl,cubeP_add,cubeP_rotate,gk,zero_add];rfl
    refine ⟨h,r+1,zero,hh,?_⟩
    intro x
    have sum : (∑ j ∈ s, g (toggle (toggle x j) i)) = r*g (toggle x i) := by
      rw [←gs]
      apply sum_congr rfl
      intro j _
      rw [togglesCommute]
    rw [sum_insert hi]
    simp only [h,Pi.add_apply,rotate,toggleTwice,sum_add_distrib,gs,sum]
    ring

theorem cubeSquare (f : Word n → ℤ) (nz : f ≠ 0) (ker : cubeP f = 0) :
    ∃ a : ℕ, n = a^2 + 3 := by
  obtain ⟨g,r,gn,gk,gs⟩ := integralEigen f nz ker univ
  have eig : cubeA g = fun x => r*g x := funext gs
  have eig2 : cubeA (cubeA g) = fun x => r^2*g x := by
    rw [eig]
    funext x
    simp only [cubeA,←mul_sum,gs]
    ring
  obtain ⟨x,hx⟩ : ∃ x, g x ≠ 0 := by
    by_contra! h
    exact gn (funext h)
  have e := congrFun gk x
  rw [cubeP,eig2,eig,Pi.zero_apply] at e
  have eq : ((r-1)^2+3-n)*g x=0 := by linarith only [e]
  have base := (mul_eq_zero.mp eq).resolve_right hx
  refine ⟨(r-1).natAbs,?_⟩
  have h : (n:ℤ) = ((r-1).natAbs:ℤ)^2 + 3 := by
    rw [Int.natCast_natAbs,sq_abs]
    linarith
  exact_mod_cast h

theorem cubeSquareOfConstant (np : 8 ≤ n) (h : Word n → ℤ) (eq : ∀ x, cubeP h x = 8) :
    ∃ a : ℕ, n = a^2 + 3 := by
  let v : ℤ := n*n - 2*n + (4-(n:ℤ))
  have large : 8 < v := by
    have h : (8:ℤ) ≤ n := by exact_mod_cast np
    unfold v
    nlinarith
  let f := fun x => v*h x-8
  have nz : f ≠ 0 := by
    intro z
    have e : v*h 0-8=0 := congrFun z 0
    rcases lt_or_ge (h 0) 1 with small|big
    · have a : h 0 ≤ 0 := by omega
      nlinarith
    · nlinarith
  have ax : cubeA f = fun x => v*cubeA h x - (n:ℤ)*8 := by
    funext x
    simp [cubeA,f,sum_sub_distrib,←mul_sum]
  have axx : cubeA (cubeA f) = fun x => v*cubeA (cubeA h) x - (n:ℤ)*(n*8) := by
    rw [ax];funext x
    simp [cubeA,sum_sub_distrib,←mul_sum]
  apply cubeSquare f nz
  funext x
  rw [cubeP,axx,ax,Pi.zero_apply]
  change _ - 2 * _ + _ * (v*h x-8)=0
  have sub := congrArg (v * ·) (eq x)
  unfold cubeP at sub
  unfold v at sub ⊢
  linarith only [sub]

end
end Astra.Hamming
