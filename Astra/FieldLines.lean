module

public import Astra.Palette
public import Astra.Rough

/-!
# Products of projective colorings

Each prime factor of q supplies its own extension field. The line
directions and the final two slope checks are combined coordinatewise.
Thus the binary input alphabet may be shrunk to any suitable product
without assuming that a finite field of composite non-prime-power order exists.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Astra.Alphabet
open scoped Classical LinearAlgebra.Projectivization
noncomputable section

variable {b n m u q s z p h t v w : ℕ} {P A G I J : Type}

def Lines (m q s h : ℕ) : Prop :=
  ∃ (P A G : Type) (_ : AddCommGroup P) (_ : AddCommGroup A) (_ : AddCommGroup G)
    (_ : Fintype P) (_ : Fintype A) (_ : Fintype G),
    Fintype.card P = q ∧ Fintype.card A = q^s ∧ Fintype.card G = (q^s)^2 ∧
    (∃ d : Fin h → P →+ A, ∀ a, ∃ i x, d i x = a) ∧ (∃ f : Fin m → A →+ G, SpanPairs f)

theorem oneLines (m s : ℕ) : Lines m 1 s 1 := by
  refine ⟨ZMod 1,ZMod 1,ZMod 1,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,ZMod.card 1,by simp,
    by simp,⟨fun _ => 0,fun _ => ⟨0,0,Subsingleton.elim _ _⟩⟩,
    fun _ => 0,fun _ _ _ _ => ⟨0,0,Subsingleton.elim _ _⟩⟩

theorem prodSpan [AddCommGroup A] [AddCommGroup G] [AddCommGroup I] [AddCommGroup J]
    {f : Fin m → A →+ G} {g : Fin m → I →+ J} (hf : SpanPairs f) (hg : SpanPairs g) :
    SpanPairs (fun i => (f i).prodMap (g i)) := by
  rintro i j ne ⟨a,b⟩
  obtain ⟨x,y,h⟩ := hf i j ne a
  obtain ⟨u,v,k⟩ := hg i j ne b
  exact ⟨(x,u),(y,v),Prod.ext h k⟩

theorem Lines.prod (fst : Lines m p s h) (snd : Lines m q s t) :
    Lines m (p*q) s (h*t) := by
  obtain ⟨P,A,G,_,_,_,_,_,_,a,b,c,⟨d,u⟩,f,r⟩ := fst
  obtain ⟨Q,I,J,_,_,_,_,_,_,x,y,z,⟨e,v⟩,g,w⟩ := snd
  let eq : Fin (h*t) ≃ Fin h × Fin t := Fintype.equivOfCardEq (by simp)
  refine ⟨P × Q,A × I,G × J,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,by simp [a,x],by simp [b,y,mul_pow],
    by simp [c,z,mul_pow],⟨fun i => (d (eq i).1).prodMap (e (eq i).2),?_⟩,
    _,prodSpan r w⟩
  rintro ⟨l,k⟩
  obtain ⟨i,X,r1⟩ := u l
  obtain ⟨j,Y,r2⟩ := v k
  refine ⟨eq.symm (i,j),(X,Y),?_⟩
  simp only [Equiv.apply_symm_apply]
  exact Prod.ext r1 r2

theorem fieldLines (prime : p.Prime) (sp : 0 < s) (en : m ≤ p^s) (low : z < p) :
    ∃ h, Lines m p s h ∧ z*(h*p) ≤ (z+1)*p^s := by
  let _ : Fact p.Prime := ⟨prime⟩
  let F := GaloisField p s
  let _ : Fintype F := Fintype.ofFinite F
  have count : Fintype.card F = p^s := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card p _ sp.ne'
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin m) (β:=F)
    (by simpa [count] using en)
  let L := ℙ (ZMod p) F
  let _ : Fintype L := Fintype.ofFinite L
  let h := Fintype.card L
  let E : Fin h ≃ L := Fintype.equivOfCardEq (Fintype.card_fin _)
  have size : p^s - 1 = h*(p-1) := by
    simpa only [Nat.card_eq_fintype_card,count,ZMod.card] using Projectivization.card (ZMod p) F
  have main : z*(h*p) ≤ (z+1)*p^s := by
    have e' : z*p ≤ (z+1)*(p-1) := by
      rw [Nat.mul_sub,Nat.mul_one]
      have r : z*p + (z+1) ≤ (z+1)*p := by linarith only [low]
      omega
    calc
      _ = h*(z*p) := by ring
      _ ≤ h*((z+1)*(p-1)) := Nat.mul_le_mul_left _ e'
      _ = (z+1)*(h*(p-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (size.symm.le.trans (Nat.sub_le _ _))
  refine ⟨h,⟨ZMod p,F,F × F,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,ZMod.card _,count,by simp [count,sq],
    ⟨fun i => (LinearMap.toSpanSingleton (ZMod p) F (E i).rep).toAddMonoidHom,?_⟩,
    _,slopeSpan e⟩,main⟩
  intro a
  by_cases same : a=0
  · have ne := one_ne_zero (α:=F)
    exact ⟨E.symm (Projectivization.mk (ZMod p) 1 ne),0,by rw [map_zero,same]⟩
  let i := Projectivization.mk (ZMod p) a same
  obtain ⟨d,hd⟩ := (Projectivization.mk_eq_mk_iff' (ZMod p) _ i.rep same i.rep_ne_zero).mp
    (Projectivization.mk_rep i).symm
  refine ⟨E.symm i,d,?_⟩
  simp only [Equiv.apply_symm_apply]
  exact hd

theorem listLines (sp : 0 < s) (en : m ≤ z^s) (l : List ℕ)
    (factors : ∀ p ∈ l, Nat.Prime p ∧ z < p) :
    ∃ h, Lines m l.prod s h ∧ z^l.length*(h*l.prod) ≤ (z+1)^l.length*l.prod^s := by
  induction l with
  | nil => exact ⟨1,oneLines m s,by simp⟩
  | cons p l ih =>
    obtain ⟨pr,lo⟩ := factors p (List.mem_cons_self ..)
    obtain ⟨w,a,x⟩ := fieldLines pr sp (en.trans (Nat.pow_le_pow_left lo.le s)) lo
    obtain ⟨t,b,y⟩ := ih (fun q hq => factors q (List.mem_cons_of_mem _ hq))
    rw [List.prod_cons,List.length_cons]
    refine ⟨w*t,a.prod b,?_⟩
    rw [pow_succ,pow_succ,mul_pow p l.prod]
    linarith only [Nat.mul_le_mul x y]

end
end Astra.Hamming
