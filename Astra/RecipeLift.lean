module

public import Astra.RecipeLimit
public import Astra.Tune
public import Astra.Reprice

/-!
# Linking the arithmetic model to the coloring constructions

The span hypothesis counts zero only once, including for product
alphabets. A certified price below involves an actual exact cover
and an arithmetic derivation of the denominator.
-/
@[expose] public section

namespace Astra.Recipe
open Astra.Hamming Astra.Alphabet Finset
open scoped Classical
noncomputable section

variable {w t a v u b q s n k h m j : ℕ}

theorem spanCount (line : Lines m q s h) : q^s ≤ 1 + (q-1)*h := by
  obtain ⟨P,A,G,_,_,_,_,_,_,cp,ca,_,⟨d,seen⟩,_⟩ := line
  let S : Finset P := univ.erase 0
  have small : S.card = q-1 := by simp [S,cp]
  have sub : (univ : Finset A) ⊆ insert 0 ((univ : Finset (Fin h)).biUnion
      fun i => S.image (d i)) := by
    intro x _
    obtain ⟨i,y,rfl⟩ := seen x
    by_cases zero : y=0
    · simp [zero]
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr
      ⟨y,mem_erase.mpr ⟨zero,mem_univ _⟩,rfl⟩⟩)
  have f := (card_le_card sub).trans (card_insert_le _ _)
  have g : ((univ : Finset (Fin h)).biUnion fun i => S.image (d i)).card ≤ h*(q-1) := by
    apply card_biUnion_le.trans
    have e : ∑ _i : Fin h, S.card = h*(q-1) := by simp [small]
    exact (sum_le_sum (fun _ _ => card_image_le)).trans_eq e
  rw [card_univ,ca] at f
  rw [mul_comm (q-1)]
  omega

theorem Builds.fromLines (p : Builds w t a) (line : Lines m q s h)
    (qp : 0 < q) (qt : q ≤ t) (sp : 0 < s) :
    Builds ((w-1)*h+1) (q^s) (a*s) :=
  p.line qp qt sp line.pos (spanCount line) (by omega)

theorem Builds.fromField (p : Builds w t a) (prime : Nat.Prime q) (qt : q ≤ t*2^v)
    (sp : 0 < s) : Builds (spreadWidth (w*2^v) q s) (q^s) ((a+v)*s) := by
  have div : q-1 ∣ q^s-1 := by simpa using Nat.sub_dvd_pow_sub_pow q 1 s
  have span : q^s ≤ 1+(q-1)*((q^s-1)/(q-1)) := by
    rw [Nat.mul_div_cancel' div]
    omega
  have hp : 0 < (q^s-1)/(q-1) := by
    apply Nat.div_pos _ (by have := prime.two_le;omega)
    exact Nat.sub_le_sub_right (Nat.le_self_pow sp.ne' q) _
  exact (p.product (.seed le_rfl)).line prime.pos qt sp hp span (by unfold spreadWidth;omega)

theorem Builds.relabel (p : Builds w t a)
    (size : 0 < u) (small : u ≤ t*2^v) (base : 2^b ≤ m) (fit : m*(w*2^v) ≤ n) :
    Builds n (2^b*u) (b+(a+v)) :=
  ((Builds.seed base).product ((p.product (.seed le_rfl)).merge size small le_rfl)).merge
    (by positivity) le_rfl fit

/-- A fitting derivation and a real cover at its nominal size. -/
def Certified (n t : ℕ) : Prop :=
  (∃ a : ℕ, Builds n t a) ∧
  ∃ D : Finset (Word n), Exact 2 D ∧ D.card*t^2 ≤ 2*2^n

theorem Certified.pos (c : Certified n t) : 0 < t := by
  obtain ⟨a,p⟩ := c.1
  exact p.bounds.1

theorem Certified.realizes (c : Certified n t) :
    exactDensity 2 n ≤ exactPrice n t ∧ ballDensity 2 n ≤ ballPrice n t := by
  obtain ⟨D,cov,h⟩ := c.2
  obtain ⟨x,y⟩ := densityPairCost (pow_pos c.pos 2) cov h
  have a : (2:ℝ)*(n.choose 2) = (n:ℝ)*(n-1) := by
    have f : (2:ℝ)*(n.choose 2)+n = (n:ℝ)*n := by exact_mod_cast sphereDouble n
    linarith
  have b : (2:ℝ)*volume n 2=(n:ℝ)^2+n+2 := by
    exact_mod_cast (show 2*volume n 2=n^2+n+2 by linarith only [ballDouble n])
  rw [a,Nat.cast_pow] at x
  rw [b,Nat.cast_pow] at y
  exact ⟨x,y⟩

end
end Astra.Recipe
