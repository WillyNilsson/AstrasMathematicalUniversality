module

public import Astra.ManyColors

/-!
# Interpolation checks over a product of fields

One field is used for each prime factor, repeated according to
multiplicity. Only the factors need to have enough evaluation points.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Filter Asymptotics
open scoped Classical
noncomputable section

variable {m n r b w t u v q h k a : ℕ} {Y A G I : Type}

variable {K : Type} [Field K]

def evalColumn (r : ℕ) (a : K) : K →+ (Fin r → K) where
  toFun x := fun j => a^j.val * x
  map_zero' := by ext;simp
  map_add' x y := by ext;simp [mul_add]

theorem evalSpans (r : ℕ) (e : Fin m ↪ K) : Spans r (fun i => evalColumn r (e i)) := by
  intro S sz z
  let f : Fin r ≃ S := (Fintype.equivFinOfCardEq (by simpa using sz)).symm
  let g : Fin r ↪ Fin m := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  have em : univ.map g = S := by
    ext a
    rw [Finset.mem_map]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact (f i).property
    · intro ha
      obtain ⟨i,hi⟩ := f.surjective ⟨a,ha⟩
      exact ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  obtain ⟨x,hx⟩ := interpolate (g.trans e) z
  let p := Function.extend g x (fun _ => 0)
  refine ⟨p,?_⟩
  rw [←em,sum_map]
  funext j
  rw [Finset.sum_apply]
  simp only [p,g.injective.extend_apply]
  exact hx j

def ManyChecks (r m a : ℕ) : Prop :=
  ∃ (A G : Type) (_ : AddCommGroup A) (_ : AddCommGroup G)
    (_ : Fintype A) (_ : Fintype G), Fintype.card A = a ∧ Fintype.card G = a^r ∧
    ∃ d : Fin m → A →+ G, Spans r d

theorem ManyChecks.prod (x : ManyChecks r m a) (y : ManyChecks r m b) :
    ManyChecks r m (a*b) := by
  obtain ⟨A,G,_,_,_,_,ca,cg,d,sd⟩ := x
  obtain ⟨B,H,_,_,_,_,cb,ch,f,sf⟩ := y
  refine ⟨A × B,G × H,inferInstance,inferInstance,inferInstance,inferInstance,
    by rw [Fintype.card_prod,ca,cb],by rw [Fintype.card_prod,cg,ch,mul_pow],
    fun i => (d i).prodMap (f i),?_⟩
  rintro S h ⟨z,t⟩
  obtain ⟨p,hp⟩ := sd S h z
  obtain ⟨q,hq⟩ := sf S h t
  exact ⟨fun i => (p i,q i),Prod.ext ((Prod.fst_sum ..).trans hp) ((Prod.snd_sum ..).trans hq)⟩

theorem ManyChecks.fromList (r : ℕ) (l : List ℕ)
    (ok : ∀ p ∈ l, Nat.Prime p ∧ m ≤ p) : ManyChecks r m l.prod := by
  induction l with
  | nil =>
    refine ⟨ZMod 1,ZMod 1,inferInstance,inferInstance,inferInstance,inferInstance,
      ZMod.card 1,by simp,fun _ => 0,?_⟩
    exact fun _ _ _ => ⟨0,Subsingleton.elim _ _⟩
  | cons p l ih =>
    obtain ⟨prime,large⟩ := ok p (List.mem_cons_self ..)
    let _ : Fact p.Prime := ⟨prime⟩
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin m) (β:=ZMod p)
      (by simpa using large)
    rw [List.prod_cons]
    apply ManyChecks.prod _ (ih (fun q h => ok q (List.mem_cons_of_mem _ h)))
    exact ⟨ZMod p,Fin r → ZMod p,inferInstance,inferInstance,inferInstance,inferInstance,
      ZMod.card p,by simp,_,evalSpans r e⟩

theorem ManyChecks.ofFactors (r : ℕ) (ap : 0 < a) (ok : ∀ p ∈ a.primeFactorsList, m ≤ p) :
    ManyChecks r m a := by
  have h := ManyChecks.fromList r a.primeFactorsList (fun p hp =>
    ⟨Nat.prime_of_mem_primeFactorsList hp,ok p hp⟩)
  rwa [Nat.prod_primeFactorsList ap.ne'] at h

theorem SphereColors.byChecks (base : SphereColors m r Y) (src : Supply w t)
    (checks : ManyChecks r m a) (size : a ≤ t) (fit : m*w ≤ n) :
    ∃ (G : Type) (_ : Fintype G), Fintype.card G = a^r ∧ SphereColors n r (Y × G) := by
  obtain ⟨F,_,ct,c⟩ := src
  obtain ⟨A,G,_,_,_,_,ca,cg,d,s⟩ := checks
  have colors := c.map (A:=A) (by rw [ct,ca];exact size)
  exact ⟨G,inferInstance,cg,base.lift colors s fit⟩

end
end Astra.Hamming
