import V88.Descent

/-!
Pass between a box on samples and one local row per site. The full
array is indexed by the product of the local alphabets. Repeated samples
are summed before applying the squared bound.
-/

open Finset NumberField Real Tensor TensorClass Partitions
open Fintype (card)
open scoped NumberField.House Classical

noncomputable section

namespace V88.Grid

variable {W X Ω R : Type} [Fintype Ω] [CommRing R] {Q : Finset W}
    {I : Q → Type} [∀ v, Fintype (I v)]
    {κ : Partitions W Ω} {τ : Partitions W X}

def collect {Y : Type} (f : Ω → Y) (μ : Ω → R) (y : Y) : R :=
  ∑ s with f s = y, μ s

theorem weighted {Y : Type} [Fintype Y] (f : Ω → Y) (μ : Ω → R) (c : Y → R) :
    ∑ y, c y * collect f μ y = ∑ s, c (f s) * μ s := by
  refine Eq.trans ?_ (sum_fiberwise univ f fun s => c (f s) * μ s)
  refine sum_congr rfl fun y _ => ?_
  rw [collect, mul_sum]
  exact sum_congr rfl fun s mem => by rw [(mem_filter.mp mem).2]

def box (f : Ω → ∀ v, I v) (u : ∀ v, X → I v → Bool) : Set (X × Ω) :=
  {z | ∀ v, u v z.1 (f z.2 v)}

theorem evaluate (f : Ω → ∀ v, I v) (μ : Ω → R) (u : ∀ v, X → I v → Bool) :
    (fun o => Axis.contract (collect f μ) (Axis.base u o)) = fibreSum (box f u) μ := by
  funext o
  rw [Axis.contract, weighted f μ (fun y => ∏ v, (Axis.base u o v (y v) : R)),
    fibreSum_apply, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  simp only [Axis.base, Signs.bit, Int.cast_ite, Int.cast_one, Int.cast_zero, prod_boole,
    mem_univ, forall_const, box, Set.mem_ofPred_eq, ite_mul, one_mul, zero_mul]
  congr 1

omit [Fintype Ω] [∀ v, Fintype (I v)] in
theorem box_ok {f : Ω → ∀ v, I v}
    (see : ∀ (v : Q) s t, κ v s t ↔ f s v = f t v)
    {u : ∀ v, X → I v → Bool}
    (respect : ∀ (v : Q) o o', τ v o o' → u v o = u v o') :
    (τ.prod κ).IsBox (box f u) := by
  intro z near v
  obtain ⟨y, mem, ho, hs⟩ := near v
  rw [respect v _ _ ho, (see v _ _).mp hs]
  exact mem v

omit [Fintype Ω] [∀ v, Fintype (I v)] in
theorem rows_of_box {f : Ω → ∀ v, I v}
    (see : ∀ (v : Q) s t, κ v s t ↔ f s v = f t v)
    (out : ∀ w ∉ Q, (∀ s t, κ w s t) ∧ (∀ o o', τ w o o'))
    (sites : ∀ _ : W, Nonempty Q)
    {E : Set (X × Ω)} (hE : (τ.prod κ).IsBox E) :
    ∃ u : ∀ v, X → I v → Bool, (∀ (v : Q) o o', τ v o o' → u v o = u v o') ∧
      box f u = E := by
  let u := fun (v : Q) o i => decide (∃ z ∈ E, τ v o z.1 ∧ f z.2 v = i)
  refine ⟨u, ?_, ?_⟩
  · intro v o o' h
    funext i
    have same z : τ v o z ↔ τ v o' z :=
      ⟨(τ v).trans' ((τ v).symm' h), (τ v).trans' h⟩
    simp only [u, same]
  · ext z
    constructor
    · intro hz
      apply hE z
      intro w
      by_cases hw : w ∈ Q
      · let v : Q := ⟨w,hw⟩
        obtain ⟨y,mem,ho,hs⟩ := of_decide_eq_true (hz v)
        exact ⟨y,mem,ho,(see v _ _).mpr hs.symm⟩
      · obtain ⟨v⟩ := sites w
        obtain ⟨y,mem,_⟩ := of_decide_eq_true (hz v)
        exact ⟨y,mem,(out w hw).2 _ _, (out w hw).1 _ _⟩
    · exact fun hz v => decide_eq_true ⟨z,hz,(τ v).refl' _,rfl⟩

end V88.Grid
