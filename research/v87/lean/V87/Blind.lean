import V87.Order
open Function Discrete Finset ModP ModP.CenteredFamily CatZeroCone
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open OAI.NumberTheory.Transcendence.PeriodBounds
open scoped NNReal RealInnerProductSpace Alphabet

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
namespace V87.Families
noncomputable section
set_option linter.concreteInstances false

variable [Digit] {X : Type*} [CatZeroCone X] [EntropyCone X]
  {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]

open State

open OAI.NumberTheory.Transcendence.Schanuel.CAT

variable {α β : Type} (R : Arena)

theorem read_refines {f : A → α} {g : A → β} (eq : R.read f 1 = R.read g 1) :
    Refines f g := by
  let := Fintype.ofFinite A
  have cmp := Wire.lower R f g
  rw [eq, dist_self] at cmp
  have le := shannon_mono (.snd : Refines (f ⊔ᵣ g) g)
  have he : shannon (f ⊔ᵣ g) - shannon f = 0 := by
    have left : shannon f ≤ shannon (f ⊔ᵣ g) := shannon_mono .fst
    change shannon g ≤ shannon (f ⊔ᵣ g) at le
    linarith
  rw [shannon_eq_entropy, shannon_eq_entropy] at he
  change univ.entropy (fun t => (f t, g t)) - _ = _ at he
  rw [entropy_prod_eq, add_sub_cancel_left] at he
  exact fun _ _ h => (cond_zero.mp he) h

/-- Exact, combinatorial criterion. It detects a failure of the gate
to respect either direction of the observed equivalence relation. -/
theorem movement_zero [AddCommGroup B] (f : A → B) (g : A → α) (k : B → β) :
    Arena.displacement f (R.read g 1) (R.read k 1) = 0 ↔
      ∀ a a' b b', g a = g a' → (k b = k b' ↔ k (b + f a) = k (b' + f a')) := by
  let h := Prod.map g k
  let l := h ∘ (PeriodBounds.shear f).symm
  rw [Arena.displacement, ← R.read_pair _ _ zero_le_one, R.run_read _ _ zero_le_one,
    dist_eq_zero]
  change R.read l 1 = R.read h 1 ↔ _
  constructor
  · intro eq a a' b b' gg
    constructor
    · intro kk
      have q := read_refines R eq.symm (x := (a,b)) (x' := (a',b')) (Prod.ext gg kk)
      exact congrArg Prod.snd q
    · intro kk
      have q := read_refines R eq (x := (a,b)) (x' := (a',b')) (Prod.ext gg kk)
      exact congrArg Prod.snd q
  · intro test
    apply Wire.equal R
    rintro ⟨a,b⟩ ⟨a',b'⟩
    change (g a, k (b + f a)) = (g a', k (b' + f a')) ↔ (g a,k b) = (g a',k b')
    simp only [Prod.mk.injEq]
    exact and_congr_right fun gg => (test _ _ _ _ gg).symm

/-- The entropy defect cannot see the addition of a constant offset,
even with completely general states. -/
theorem defect_translate [AddCommGroup B] (f : A → B) (c : B) (x : R A) (y : R B) :
    Arena.defect (fun a => f a + c) x y = Arena.defect f x y := by
  let u := fun p : A × B => p.2 - (f p.1 + c)
  let v := fun p : A × B => p.2 - f p.1
  have ray : R.readRay u = R.readRay v := by
    apply Ray.ext
    intro t
    have eq (a b) : u a = u b ↔ v a = v b := by simp [u, v, ← sub_sub]
    have l : Refines u v := fun _ _ h => (eq _ _).mp h
    have r : Refines v u := fun _ _ h => (eq _ _).mpr h
    have d := R.dist_read_of_refines l t.2
    rw [shannon_eq l r, sub_self, mul_zero] at d
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp d)
  change (R.readRay u).bus (x ⊠ y) + R.length y =
    (R.readRay v).bus (x ⊠ y) + R.length y
  rw [ray]

theorem constant_zero [AddCommGroup B] (c : B) (x : R A) (y : R B) :
    Arena.defect (fun _ => c) x y = 0 := by
  let l := R.readRay (fun _ : A => ())
  let r := R.readRay (id : B → B)
  have same : R.readRay (fun p : A × B => p.2 - c) = l.pack r := by
    apply Ray.ext
    intro t
    let u := fun p : A × B => p.2 - c
    let v := Prod.map (fun _ : A => ()) (id : B → B)
    have eq (a b) : u a = u b ↔ v a = v b := by simp [u, v, Prod.map]
    have a : Refines u v := fun _ _ h => (eq _ _).mp h
    have b : Refines v u := fun _ _ h => (eq _ _).mpr h
    have d := R.dist_read_of_refines a t.2
    rw [shannon_eq a b, sub_self, mul_zero] at d
    exact (dist_eq_zero.mp (sq_eq_zero_iff.mp d)).trans (R.read_pair _ _ t.2)
  have empty : l.bus x = 0 := by
    have le := l.bus_sub_le x (l 0)
    have ge := l.bus_sub_le (l 0) x
    have sp : l.speed = 0 := by simp [l, shannon_const]
    rw [l.bus_ray, sp] at le ge
    linarith
  change (R.readRay (fun p : A × B => p.2 - c)).bus (x ⊠ y) + R.length y = 0
  rw [same, Ray.bus_pack, empty, zero_add, Arena.length_def, ← R.readRay_id]
  exact add_neg_cancel _

/-- Three distinct symbols suffice. The second observation reports only
whether the second coordinate is zero. -/
theorem blind [AddCommGroup B] [DecidableEq B] (c v : B) (hc : c ≠ 0) (hv : v ≠ 0)
    (diff : v ≠ -c) (g : A → α) :
    let k := fun b : B => decide (b = 0)
    let f := fun _ : A => c
    Arena.defect f (R.read g 1) (R.read k 1) = 0 ∧
    0 < Arena.displacement f (R.read g 1) (R.read k 1) ∧
    ¬ LeAlong f (infoComp X k) (infoComp X g) := by
  intro k f
  have bad : Arena.displacement f (R.read g 1) (R.read k 1) ≠ 0 := by
    intro h
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    have eq := ((movement_zero R f g k).mp h a a (-c) v rfl).mp (by simp [k, hc, hv])
    have hn : v + c ≠ 0 := fun p => diff (eq_neg_of_add_eq_zero_left p)
    simp [k,f,hn] at eq
  exact ⟨constant_zero R c _ _, lt_of_le_of_ne dist_nonneg bad.symm,
    fun h => bad ((order_iff X R f g k).mp h)⟩

end
end V87.Families
