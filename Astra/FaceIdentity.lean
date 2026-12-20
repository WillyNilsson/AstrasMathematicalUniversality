module

public import Astra.CubeSpectrum

/-!
# A quadratic identity for a pair of distance-two spheres

The four vertices on the face through two partners contribute to
a common convolution. The two parts of the result live on opposite
parities of the cube.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {x y z : Word n}

def deltaCube (y x : Word n) : ℤ := if hammingDist x y = 0 then 1 else 0

def localScore (d : ℕ) : ℤ := if d=0 then 2 else if d=1 then -1 else if d=2 then 1 else 0

theorem cubeHits (p : ℕ → Prop) [DecidablePred p] (x y : Word n) :
    cubeA (fun v => if p (hammingDist v y) then 1 else 0) x = (hits p x y:ℤ) := by
  simp only [cubeA,hits,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp

theorem cubeA_delta (y : Word n) :
    cubeA (deltaCube y) = fun v => if hammingDist v y = 1 then 1 else 0 := by
  funext x
  have e := cubeHits (· = 0) x y
  rw [hits_count] at e
  unfold deltaCube
  rw [e]
  generalize hammingDist x y = a
  rcases Nat.eq_zero_or_pos a with z|p
  · simp [z]
  by_cases one : a = 1
  · simp [one]
  · simp [one,show a-1 ≠ 0 by omega]

theorem cubeP_delta (x y : Word n) :
    cubeP (deltaCube y) x = 2*localScore (hammingDist x y) := by
  have e := cubeHits (· = 1) x y
  rw [hits_count] at e
  rw [cubeP,cubeA_delta,e]
  unfold deltaCube localScore
  dsimp only
  generalize hammingDist x y = a
  by_cases h : a ≤ 2
  · interval_cases a <;> simp
  · simp [show a-1 ≠ 1 by omega,show a ≠ 0 by omega,
      show a ≠ 1 by omega,show a ≠ 2 by omega]

def Wide (x y z : Word n) : Prop :=
  hammingDist x y=1 ∨ hammingDist x z=1 ∨ hammingDist x y=3 ∧ hammingDist x z=3

theorem possiblePair (x : Word n) (d : hammingDist y z=2) :
    ∃ k : ℕ, hammingDist x y + hammingDist x z = 2 + 2*k ∧
      k ≤ hammingDist x y ∧ k ≤ hammingDist x z := by
  let A := difference y x
  let B := difference z x
  have u : A.card = hammingDist x y := rfl
  have v : B.card = hammingDist x z := rfl
  have h : (A ∪ B).card = 2 + (A ∩ B).card := differing x d
  have ct := card_union_add_card_inter A B
  exact ⟨(A ∩ B).card,by omega,by rw [←u];exact card_le_card inter_subset_left,
    by rw [←v];exact card_le_card inter_subset_right⟩

theorem toggleChange (x : Word n) (i : Fin n) (ne : y i ≠ z i) :
    (hammingDist (toggle x i) y + 1 = hammingDist x y ∧
      hammingDist (toggle x i) z = hammingDist x z + 1) ∨
    (hammingDist (toggle x i) y = hammingDist x y + 1 ∧
      hammingDist (toggle x i) z + 1 = hammingDist x z) := by
  have cond : ∀ a b c : ZMod 2, b ≠ c → (a=b ∧ a ≠ c) ∨ (a=c ∧ a ≠ b) := by decide
  have ay := toggleDistance x y i
  have az := toggleDistance x z i
  rcases cond (x i) (y i) (z i) ne with ⟨p,q⟩|⟨p,q⟩
  · simp [p] at ay
    simp [q] at az
    omega
  · simp [p] at az
    simp [q] at ay
    omega

def corner (i : Fin n) (y z : Word n) : Word n → ℤ :=
  deltaCube y + deltaCube z + rotate i (deltaCube y) + rotate i (deltaCube z)

theorem scoreRule {a b c d t u : ℕ} (p : a+b=2+2*t) (i : t ≤ a) (j : t ≤ b)
    (q : c+d=2+2*u) (k : u ≤ c) (l : u ≤ d)
    (h : (c+1=a ∧ d=b+1) ∨ (c=a+1 ∧ d+1=b)) :
    localScore a + localScore b + localScore c + localScore d =
      (if a=2 ∨ b=2 then 1 else 0) + (if a=1 ∨ b=1 ∨ a=3 ∧ b=3 then 1 else 0) := by
  have high {w : ℕ} (a : 2 < w) : localScore w=0 := by
    unfold localScore
    split_ifs <;> omega
  by_cases big : 4 ≤ t
  · rw [high (w:=a) (by omega),high (w:=b) (by omega),high (w:=c) (by omega),
      high (w:=d) (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    decide
  have e : (a=t ∧ b=t+2 ∧ c=t+1 ∧ d=t+1) ∨ (a=t+2 ∧ b=t ∧ c=t+1 ∧ d=t+1) ∨
      (a=t+1 ∧ b=t+1 ∧ c=t ∧ d=t+2) ∨ (a=t+1 ∧ b=t+1 ∧ c=t+2 ∧ d=t) := by omega
  rcases e with ⟨e1,e2,e3,e4⟩|⟨e1,e2,e3,e4⟩|⟨e1,e2,e3,e4⟩|⟨e1,e2,e3,e4⟩
  all_goals rw [e1,e2,e3,e4]
  all_goals interval_cases t <;> decide

theorem cornerRule {i : Fin n} (d : hammingDist y z=2) (ne : y i ≠ z i) (x : Word n) :
    cubeP (corner i y z) x =
      2*(if x ∈ paired y z then 1 else 0) + 2*(if Wide x y z then 1 else 0) := by
  obtain ⟨a,p,p1,p2⟩ := possiblePair x d
  obtain ⟨b,q,q1,q2⟩ := possiblePair (toggle x i) d
  have k := scoreRule p p1 p2 q q1 q2 (toggleChange x i ne)
  have e : x ∈ paired y z ↔ hammingDist x y=2 ∨ hammingDist x z=2 := by simp [paired,twoSphere]
  simp only [corner,cubeP_add,cubeP_rotate,Pi.add_apply,rotate,cubeP_delta,e,Wide]
  rw [←mul_add,←mul_add,←mul_add,←mul_add,k]
  congr!
  congr 1

end
end Astra.Hamming
