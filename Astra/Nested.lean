module

public import Astra.GrayClass

/-!
# Iterating exact-two colorings inside a repair

The translate parameter for the Gray construction gives a partition
into exact covers. This makes its output a valid input for another
repair. All costs apply to binary words.
-/
@[expose] public section

namespace Astra.Preparata
open Finset Astra.Hamming
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [CharP K 2] [Fintype K] {n l j : ℕ}

def upperHalf (a : ZMod 4) : Bool := decide (a=2 ∨ a=3)

theorem targetColors (ord : Fintype.card K = 2^(2*j+1)) (score : Word n → Check K)
    (cov : ∀ w, Exact 2 (univ.filter (fun x => w - score x ∈ targets K))) :
    TwoColors n (Word (4*j+3)) := by
  let c := fun x => (upperHalf (score x).1,(score x).2)
  have size : Fintype.card (Word (4*j+3)) ≤ Fintype.card (Bool × Digit K) := by
    rw [wordCard,Fintype.card_prod,Fintype.card_bool,Fintype.card_congr (toPair K),
      Fintype.card_prod,ord,←pow_add,←pow_succ',show 2*j+1+(2*j+1)+1=4*j+3 by omega]
  apply TwoColors.map _ size
  refine ⟨c,?_⟩
  rintro x ⟨b,t⟩
  let a : ZMod 4 := if b then 3 else 1
  obtain ⟨y,mem,d⟩ := cov (a,t) x
  have h := (mem_filter.mp mem).2
  simp only [targets,mem_insert,mem_singleton] at h
  have eq : score y = (a,t) ∨ score y = (a,t)-(1,0) := by
    rcases h with h|h
    · exact Or.inl (sub_eq_zero.mp h).symm
    · exact Or.inr (by rw [←h];abel)
  refine ⟨y,d,?_⟩
  unfold c
  rcases eq with eq|eq <;> rw [eq] <;> apply Prod.ext
  · change upperHalf a = b
    cases b <;> decide
  · rfl
  · change upperHalf (a-1) = b
    cases b <;> decide
  · exact sub_zero _

end
end Astra.Preparata

namespace Astra.Hamming
open Finset Astra.Preparata
open scoped Classical
noncomputable section

variable {n m j l t : ℕ}

def ClassCover (m n : ℕ) : Prop :=
  ∃ (I : Finset (Fin n)) (H C : Finset (Word n)), I.card=m ∧ CoreClass I H ∧
    C ⊆ H ∧ Exact 2 C ∧ C.card*m^2 ≤ 2*2^n

theorem ClassCover.loss (h : ClassCover m n) : m ≤ (n-m)*(n-m+1) := by
  obtain ⟨I,H,C,sz,core,sub,cov,price⟩ := h
  have e := core.repairLower cov sub (by rw [sz];exact price)
  simpa only [card_compl,Fintype.card_fin,sz] using e

theorem ClassCover.prices (h : ClassCover m n) (mp : 0 < m) :
    exactDensity 2 n ≤ (2:ℝ)*n.choose 2/m^2 ∧
    ballDensity 2 n ≤ (2:ℝ)*volume n 2/m^2 := by
  obtain ⟨I,H,C,sz,core,sub,cov,price⟩ := h
  have p := densityPairCost (by positivity) cov price
  push_cast at p
  exact p

theorem TwoColors.nest (colors : TwoColors (l+1) (Word (2*j+1))) (fit : prepBase j+l ≤ n) :
    ClassCover (prepBase j) n ∧ TwoColors n (Word (4*j+3)) := by
  let K := GaloisField 2 (2*j+1)
  let _ : Fintype K := Fintype.ofFinite K
  have ord : Fintype.card K = 2^(2*j+1) := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 _ (by omega)
  have e : prepBase j = 2*Fintype.card K := by rw [prepBase,ord,pow_succ' 2 (2*j+1)]
  have c := colors.map (B:=K) (by rw [ord,wordCard])
  rw [e] at fit ⊢
  refine ⟨adjacentPrep ord c fit,?_⟩
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=(K × Bool) ⊕ Fin l) (β:=Fin n)
    (by simpa [mul_comm] using fit)
  obtain ⟨g,full⟩ := c.adjacent
  exact targetColors ord (colorSum f g) (colorExact ord f full)

theorem directColors (j : ℕ) : TwoColors (3*2^j) (Word (2*j+1)) := by
  let K := GaloisField 2 (2*j+1)
  let _ : Fintype K := Fintype.ofFinite K
  have ord : Fintype.card K = 2^(2*j+1) := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 _ (by omega)
  obtain ⟨e,h⟩ := supplementExists ord
  let eq : (Word j ⊕ Word (j+1)) ≃ Fin (3*2^j) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,wordCard,wordCard,Fintype.card_fin,pow_succ];ring)
  apply TwoColors.map (A:=K) _ (by rw [ord,wordCard])
  refine columnColors (fun i => e (eq.symm i)) ?_
  intro y
  obtain ⟨i,k,ne,a⟩ := h y
  exact ⟨eq i,eq k,eq.injective.ne ne,by simp [a]⟩

theorem recursiveColors (j : ℕ) :
    ClassCover (prepBase j) (prepLength j-1) ∧ TwoColors (prepLength j-1) (Word (4*j+3)) := by
  have pos : 0 < 3*2^j := by positivity
  have h := directColors j
  have c : TwoColors (3*2^j-1+1) (Word (2*j+1)) := by rwa [Nat.sub_add_cancel pos]
  exact c.nest (by unfold prepLength;omega)

theorem smaller1064 :
    ClassCover 1024 1064 ∧ TwoColors 1064 (Word 19) :=
  TwoColors.nest (j:=4) (l:=40) tableColors (by decide)

theorem price1064 :
    exactDensity 2 1064 ≤ (141379:ℝ)/131072 ∧ ballDensity 2 1064 ≤ (566581:ℝ)/524288 := by
  obtain ⟨x,y⟩ := smaller1064.1.prices (by decide)
  have ex : Nat.choose 1064 2 = 565516 := by rw [Nat.choose_two_right]
  have ba : volume 1064 2 = 566581 := by
    rw [volume,sum_range_succ,sum_range_succ,sum_range_one,Nat.choose_zero_right,Nat.choose_one_right,ex]
  rw [ex] at x
  rw [ba] at y
  exact ⟨x.trans (by norm_num),y.trans (by norm_num)⟩

theorem nested276 :
    ClassCover 256 276 ∧ TwoColors 276 (Word 15) :=
  TwoColors.nest (j:=3) (l:=20) (recursiveColors 1).2 (by decide)

theorem nested65811 :
    ClassCover 65536 65811 ∧ TwoColors 65811 (Word 31) :=
  TwoColors.nest (j:=7) (l:=275) nested276.2 (by decide)

theorem nested1049639 :
    ClassCover 1048576 1049639 ∧ TwoColors 1049639 (Word 39) :=
  TwoColors.nest (j:=9) (l:=1063) smaller1064.2 (by decide)

end
end Astra.Hamming
