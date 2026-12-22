import V88.SignedFour

/-! Three regroupings of the same four-leg integer array. The third
matrix has an overall minus sign, immaterial in size four. -/
namespace V88.SixPoint
noncomputable section

inductive Grouping
  | first
  | second
  | third
open Grouping

def mark (a b : ℕ) : Grouping → ℕ
  | first => a
  | second => b
  | third => a+b

def extra (a b : ℕ) : Grouping → ℕ
  | first => a+2*b
  | second => 2*a+b
  | third => b-a

def hiBit : Fin 4 → Bool := ![false,false,true,true]
def loBit : Fin 4 → Bool := ![false,true,false,true]

variable {K : Type} [CommRing K]

def entry (a b : K) (i j k l : Bool) : K :=
  if i = j ∧ k = l ∧ i ≠ k then a
  else if i = k ∧ j = l ∧ i ≠ j then b
  else if i = l ∧ j = k ∧ i ≠ j then -(a+b)
  else 0

def regroup (a b : K) (g : Grouping) : Mat K := fun r s =>
  match g with
  | first => entry a b (hiBit r) (loBit r) (hiBit s) (loBit s)
  | second => entry a b (hiBit r) (hiBit s) (loBit r) (loBit s)
  | third => -entry a b (hiBit r) (hiBit s) (loBit s) (loBit r)

theorem frames (a b : K) :
    regroup a b first = frame a b (-(a+b)) ∧
    regroup a b second = frame b a (-(a+b)) ∧
    regroup a b third = frame (a+b) (-a) (-b) := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [regroup,frame,hiBit,loBit,entry]

theorem coprime_cast {a b : ℕ} (co : a.Coprime b) :
    IsCoprime (a:K) (b:K) := by
  simpa using co.isCoprime.map (Int.castRingHom K)

theorem represent {a b : ℕ} (co : a.Coprime b) (le : a ≤ b) (g : Grouping) :
    ∃ x y : K, regroup (a:K) (b:K) g = frame (mark a b g : K) x y ∧
      IsCoprime x y ∧ (mark a b g : K)+x+y = 0 ∧ x-y=(extra a b g : K) := by
  cases g with
  | first =>
    have h : b.Coprime (a+b) := Nat.coprime_add_self_right.mpr co.symm
    refine ⟨b,-((a:K)+b),(frames _ _).1,?_,?_,?_⟩
    · simpa only [Nat.cast_add] using (coprime_cast (K := K) h).neg_right
    · simp [mark]
    · simp only [extra,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; ring
  | second =>
    have h : a.Coprime (a+b) := Nat.coprime_self_add_right.mpr co
    refine ⟨a,-((a:K)+b),(frames _ _).2.1,?_,?_,?_⟩
    · simpa only [Nat.cast_add] using (coprime_cast (K := K) h).neg_right
    · simp only [mark]; ring
    · simp only [extra,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; ring
  | third =>
    refine ⟨-(a:K),-(b:K),?_,(coprime_cast co).neg_neg,?_,?_⟩
    · simpa only [mark,Nat.cast_add] using (frames (a:K) b).2.2
    · simp only [mark,Nat.cast_add]; ring
    · simp only [extra,Nat.cast_sub le]; ring

theorem actual_det {a b : ℕ} (co : a.Coprime b) (le : a ≤ b) (g : Grouping) :
    (regroup (a:K) (b:K) g).det = (smith (mark a b g : K) (extra a b g : K)).det := by
  obtain ⟨x,y,h,_,e,v⟩ := represent (K := K) co le g
  rw [h,frame_det e,v]

theorem actual_rank {L : Type} [Field L] {a b : ℕ} (co : a.Coprime b)
    (le : a ≤ b) (g : Grouping) :
    (regroup (a:L) (b:L) g).rank = (smith (mark a b g : L) (extra a b g : L)).rank := by
  obtain ⟨x,y,h,u,e,v⟩ := represent (K := L) co le g
  rw [h,frame_rank u e,v]

end
end V88.SixPoint
