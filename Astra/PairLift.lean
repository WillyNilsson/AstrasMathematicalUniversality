module

public import Astra.Transfer

/-!
# A two-flip lift with reusable slopes

At distance two, two positions can share a direction whenever every
syndrome has some witness using two *different* directions. The projective
line over a field with L elements supplies L+1 directions.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {K I G : Type} [Field K] [AddCommGroup G] {n d v : ℕ}

def direction : Option K → K → K × K
  | none, x => (0,x)
  | some a, x => (x,a*x)

theorem directionSpan {a b : Option K} (ne : a ≠ b) (z : K × K) :
    ∃ x y : K, direction a x + direction b y = z := by
  obtain ⟨u,v⟩ := z
  cases a <;> cases b
  · contradiction
  · rename_i b
    exact ⟨v-b*u,u,by simp [direction,Prod.mk_add_mk]⟩
  · rename_i a
    exact ⟨u,v-a*u,by simp [direction,Prod.mk_add_mk]⟩
  · rename_i a b
    have h : a-b ≠ 0 := sub_ne_zero.mpr (fun e => ne (by rw [e]))
    let x := (v-b*u)/(a-b)
    refine ⟨x,u-x,?_⟩
    rw [direction,direction,Prod.mk_add_mk]
    apply Prod.ext
    · simp
    · change a*x+b*(u-x) = v
      have eq : x*(a-b) = v-b*u := div_mul_cancel₀ _ h
      linear_combination eq

/-- Only one valid pair with different colors is required per syndrome. -/
def ColorPairs (c : I → G) (T : Finset G) (color : I → Fin d) : Prop :=
  ∀ g, ∃ t ∈ T, ∃ i j, color i ≠ color j ∧ (t+c i)+c j = g

theorem ColorPairs.lift {c : I → G} {T : Finset G} {color : I → Fin d}
    (h : ColorPairs c T color) (β : Fin d ↪ Option K) :
    Generates 2 (fun p : I × K => (c p.1,direction (β (color p.1)) p.2)) (T ×ˢ {0}) ∅ := by
  rintro ⟨g,z⟩ _
  obtain ⟨t,ht,i,j,ne,eq⟩ := h g
  obtain ⟨x,y,hxy⟩ := directionSpan (β.injective.ne ne) z
  have neq : (i,x) ≠ (j,y) := fun e => ne (congrArg color (congrArg Prod.fst e))
  refine ⟨(t,0),mem_product.mpr ⟨ht,mem_singleton_self _⟩,
    {(i,x),(j,y)},card_pair neq,?_⟩
  rw [sum_pair neq,Prod.mk_add_mk,Prod.mk_add_mk,zero_add,←add_assoc,eq,hxy]

theorem ColorPairs.cover [Fintype I] [Fintype G] [Module (ZMod 2) G]
    {c : I → G} {T : Finset G} {color : I → Fin d}
    (h : ColorPairs c T color) (vp : 1 ≤ v) (labels : d ≤ 2^v+1)
    (fit : Fintype.card I * 2^v ≤ n) :
    ∃ C : Finset (Word n), Exact 2 C ∧ C.card*(Fintype.card G*(2^v)^2) ≤ 2^n*T.card := by
  let B := GaloisField 2 v
  let _ : Fintype B := Fintype.ofFinite B
  have ord : Fintype.card B = 2^v := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 v (by omega)
  obtain ⟨β⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin d) (β:=Option B)
    (by rw [Fintype.card_fin,Fintype.card_option,ord];exact labels)
  obtain ⟨C,cov,p⟩ := transfer (n:=n) (h.lift β)
    (by rw [Fintype.card_prod,ord];exact fit)
  rw [card_product,card_singleton,mul_one,Fintype.card_prod,Fintype.card_prod,ord,←pow_two] at p
  exact ⟨C,cov,p⟩

end
end Astra.Hamming
