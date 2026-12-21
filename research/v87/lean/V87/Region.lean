import New.Model.Gaussian.Layout.TwistedProduct
import New.Model.Gaussian.Layout.RateAdditivity

/-!
Two regions with a common core of complete labels. Reveal a report in
each region for the upper bound. Reveal the complementary indices there
for the lower bound. No relation between the two reports is required.
-/

open Tensor TopologicalSpace NumberField Gaussian Gaussian.Layout Real
open Fintype (card)

noncomputable section

namespace V87.Region

variable {Ω X Y D E : Type} [Fintype Ω] [Nonempty Ω]
  [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  [Fintype D] [Nonempty D] [Fintype E] [Nonempty E]

def cost (a b c : ℝ) (Ω X Y : Type) [Fintype Ω] [Fintype X] [Fintype Y] :=
  a * log (card Ω) + (b - a) * log (card X) + (c - a) * log (card Y)

omit [Nonempty Ω] in
theorem complete (f : Ω ≃ X × D) (g : Ω ≃ Y × E) {a b c u : ℝ}
    (add : u + a = b + c) :
    u * log (card Ω) = cost a b c Ω X Y +
      (b - a) * log (card D) + (c - a) * log (card E) := by
  have x : log (card Ω) = log (card X) + log (card D) := by
    rw [Fintype.card_congr f, Fintype.card_prod, Nat.cast_mul, log_mul] <;> positivity
  have y : log (card Ω) = log (card Y) + log (card E) := by
    rw [Fintype.card_congr g, Fintype.card_prod, Nat.cast_mul, log_mul] <;> positivity
  unfold cost
  linear_combination log (card Ω) * add + (b - a) * x + (c - a) * y

variable {K : Type} [Field K] [NumberField K] (F : GeodesicFunctional (𝓞 K))
  [F.IsHomogeneous] {A B C : NonemptyCompacts Plane}

def regions (A B C : NonemptyCompacts Plane) (x : Ω → X) (y : Ω → Y) : Layout Ω :=
  ((discreteOn A Ω).refineByFibres x B).refineByFibres y C

theorem size (ab : A ≤ B) (ac : A ≤ C)
    (add : F.ghzRateOn (B ⊔ C) + F.ghzRateOn A = F.ghzRateOn B + F.ghzRateOn C)
    (f : Ω ≃ X × D) (g : Ω ≃ Y × E) :
    log ((regions A B C (fun s => (f s).1) (fun s => (g s).1)).size F 1) =
      cost (F.ghzRateOn A) (F.ghzRateOn B) (F.ghzRateOn C) Ω X Y := by
  let L := discreteOn A Ω
  let R := L.refineByFibres (fun s => (f s).1) B
  let P := R.refineByFibres (fun s => (g s).1) C
  let Q := P.refineByFibres (fun s => (f s).2) B
  let T := Q.refineByFibres (fun s => (g s).2) C
  have upX := size_refineByFibres_le_mul_exp_sub F (L := L) (μ := 1)
    (c := fun s => (f s).1) (fun _ hp _ _ h => congrArg (fun s => (f s).1) (h hp)) ab
  have upY := size_refineByFibres_le_mul_exp_sub F (L := R) (μ := 1)
    (c := fun s => (g s).1) (fun _ hp _ _ h => congrArg (fun s => (g s).1) (h.1 hp)) ac
  have loX := size_refineByFibres_le_mul_exp_sub F (L := P) (μ := 1)
    (c := fun s => (f s).2) (fun _ hp _ _ h => congrArg (fun s => (f s).2) (h.1.1 hp)) ab
  have loY := size_refineByFibres_le_mul_exp_sub F (L := Q) (μ := 1)
    (c := fun s => (g s).2) (fun _ hp _ _ h => congrArg (fun s => (g s).2) (h.1.1.1 hp)) ac
  have pos : 0 < P.size F 1 :=
    (exp_pos _).trans_le (exp_le_size F (S := A) (L := P) fun _ hp _ _ h => h.1.1 hp)
  have full : ∀ p ∈ B ⊔ C, T.partitionAt p ≤ ⊥ := by
    rintro p (hp | hp) s t h
    · exact f.injective (Prod.ext (h.1.1.1.2 hp) (h.1.2 hp))
    · exact g.injective (Prod.ext (h.1.1.2 hp) (h.2 hp))
  change log (P.size F 1) = _
  apply le_antisymm
  · have hi := upY.trans (mul_le_mul_of_nonneg_right upX (exp_pos _).le)
    rw [log_le_iff_le_exp pos, cost, exp_add, exp_add, ← size_discreteOn F]
    exact hi
  · have lo := (exp_le_size F full).trans
      (loY.trans (mul_le_mul_of_nonneg_right loX (exp_pos _).le))
    rw [complete f g add, exp_add, exp_add] at lo
    exact (le_log_iff_exp_le pos).2
      ((le_of_mul_le_mul_right (le_of_mul_le_mul_right lo (exp_pos _)) (exp_pos _)))

end V87.Region
