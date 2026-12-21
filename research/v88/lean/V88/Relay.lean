import V87.Coupled

/-!
Upper bounds on the original two-report tensors. Auxiliary copies
are used only to bound the cost, never included in the output.
-/

open Tensor TopologicalSpace NumberField Gaussian Gaussian.Layout Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor.Flat
open V87
open scoped Classical

noncomputable section

namespace V88.Relay

variable {K L : Type} [Field K] [Field L] [NumberField L]
  {Ω X Y : Type} [Fintype Ω] [Nonempty Ω]
  [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

def original (x y : Triangle.Point) (f : Ω → X) (g : Ω → Y) : View Triangle.Point Ω :=
  View.copies {x} f ⊔ View.copies {y} g

def originalAAC (x y : Plane) (f : Ω → X) (g : Ω → Y) : Layout Ω :=
  Region.regions {0} {x} {y} f g

def bound (a b t r s : ℝ) (Ω X Y : Type) [Fintype Ω] [Fintype X] [Fintype Y] :=
  Region.cost t ((t+r+a)/2) ((t+s+b)/2) Ω X Y

theorem upper (p : PlanePrice (trivAV K)) (x y z : Triangle.Point)
    (f : Ω → X) (g : Ω → Y) :
    p.center (original x y f g) ≤
      bound (dist 0 x) (dist 0 y) (dist 0 z) (dist z x) (dist z y) Ω X Y := by
  let A : Finset Triangle.Point := {0,z}
  let B : Finset Triangle.Point := {0,z,x}
  let C : Finset Triangle.Point := {0,z,y}
  let W := View.copies A (id : Ω → Ω)
  let R := W ⊔ View.copies B f
  let P := R ⊔ View.copies C g
  have ab : A ⊆ B := by intro i h; simp [A,B] at h ⊢; tauto
  have ac : A ⊆ C := by intro i h; simp [A,C] at h ⊢; tauto
  have a : 0 ∈ A := by simp [A]
  have first := FiniteRegion.tell p W f ab a (fun _ hp _ _ h => congrArg f (h hp))
  have second := FiniteRegion.tell p R g ac a (fun _ hp _ _ h => congrArg g (h.1 hp))
  have old : p.center W = width A * log (Fintype.card Ω) := by
    rw [show W = View.copies A (id : Ω → Ω) from rfl, Price.center_copies,
      Finset.insert_eq_of_mem a, Nat.card_eq_fintype_card]
  have erase : original x y f g ≤ P := by
    intro i u v h
    exact ⟨fun hi => h.1.2 (by simp [B]; simp at hi; tauto),
      fun hi => h.2 (by simp [C]; simp at hi; tauto)⟩
  have result := (p.center_mono erase).trans (second.trans (add_le_add_left first _))
  rw [old] at result
  simpa only [A, B, C, Cap.width_pair, Cap.width_triangle,
    OAI.NumberTheory.Transcendence.Tensor.perim3, dist_comm x 0, dist_comm y 0,
    bound, Region.cost] using result

theorem upperAAC (F : GeodesicFunctional (𝓞 L)) [F.IsHomogeneous]
    (x y z : Plane) (f : Ω → X) (g : Ω → Y) :
    log ((originalAAC x y f g).size F 1) ≤
      bound (F.dist 0 x) (F.dist 0 y) (F.dist 0 z) (F.dist z x) (F.dist z y) Ω X Y := by
  let A : NonemptyCompacts Plane := {0,z}
  let B : NonemptyCompacts Plane := {0,z,x}
  let C : NonemptyCompacts Plane := {0,z,y}
  let W := discreteOn A Ω
  let R := W.refineByFibres f B
  let P := R.refineByFibres g C
  have ab : A ≤ B := by intro i h; simp [A,B] at h ⊢; tauto
  have ac : A ≤ C := by intro i h; simp [A,C] at h ⊢; tauto
  have first := size_refineByFibres_le_mul_exp_sub F (L := W) (μ := 1)
    (c := f) (fun _ hp _ _ h => congrArg f (h hp)) ab
  have second := size_refineByFibres_le_mul_exp_sub F (L := R) (μ := 1)
    (c := g) (fun _ hp _ _ h => congrArg g (h.1 hp)) ac
  have erase : (originalAAC x y f g).size F 1 ≤ P.size F 1 := by
    apply size_le_of_partitionAt F
    intro i u v h
    exact ⟨⟨fun hi => h.1.1 (by simp [A]; simp at hi; tauto),
      fun hi => h.1.2 (by simp [B]; simp at hi; tauto)⟩,
      fun hi => h.2 (by simp [C]; simp at hi; tauto)⟩
  have result := erase.trans (second.trans (mul_le_mul_of_nonneg_right first (exp_pos _).le))
  have pos : 0 < (originalAAC x y f g).size F 1 :=
    (exp_pos _).trans_le (exp_le_size F (S := {0}) (L := originalAAC x y f g)
      fun _ hp _ _ h => h.1.1 hp)
  have ex : F.ghzRateOn B = (F.dist 0 z + F.dist z x + F.dist 0 x)/2 := by
    have e := Triangle.rate F 0 z x
    rw [F.dist_comm x 0] at e
    exact (eq_div_iff_mul_eq (by norm_num : (2:ℝ) ≠ 0)).2 (by rw [mul_comm]; exact e)
  have ey : F.ghzRateOn C = (F.dist 0 z + F.dist z y + F.dist 0 y)/2 := by
    have e := Triangle.rate F 0 z y
    rw [F.dist_comm y 0] at e
    exact (eq_div_iff_mul_eq (by norm_num : (2:ℝ) ≠ 0)).2 (by rw [mul_comm]; exact e)
  rw [log_le_iff_le_exp pos, bound, ← ex, ← ey, ← F.ghzRateOn_pair,
    Region.cost, exp_add, exp_add, ← size_discreteOn F]
  exact result

end V88.Relay
