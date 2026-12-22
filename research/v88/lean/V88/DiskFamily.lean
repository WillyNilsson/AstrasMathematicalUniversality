import V88.DiskPair
import V88.MassInverse

/-! Build the actual decoder by discarding one center at each point.
If a disk contains the point that is the center to discard. -/
namespace V88.View
open Finset
noncomputable section

structure Family where
  centers : Finset ℂ
  many : 3 ≤ centers.card
  gap : ∀ i ∈ centers, ∀ j ∈ centers, i ≠ j → 2 < ‖i-j‖

namespace Family
variable (A : Family)

theorem discard (z : Point) :
    ∃ c ∈ A.centers, ∀ i ∈ A.centers, ¬exterior i z → i = c := by
  by_cases h : ∃ c ∈ A.centers, ¬exterior c z
  · obtain ⟨c,hc,hn⟩ := h
    exact ⟨c,hc,fun i hi he => disjoint A.centers A.gap i hi c hc z he hn⟩
  have H := A.many
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < A.centers.card by omega)
  exact ⟨c,hc,fun i hi he => (h ⟨i,hi,he⟩).elim⟩

def takeAt (z : Point) : Finset ℂ := A.centers.erase (A.discard z).choose

theorem take_card (z : Point) :
    ((A.takeAt z).card:ℝ) = A.centers.card-1 := by
  have h := card_erase_add_one (A.discard z).choose_spec.1
  apply eq_sub_of_add_eq
  exact_mod_cast h

theorem chosen {z : Point} {i : ℂ} (h : i ∈ A.takeAt z) :
    i ∈ A.centers ∧ exterior i z := by
  obtain ⟨ne,mem⟩ := mem_erase.mp h
  exact ⟨mem,Classical.byContradiction fun he => ne ((A.discard z).choose_spec.2 i mem he)⟩

theorem divided {z t : Point} {i j : ℂ} (hi : i ∈ A.takeAt z) (hj : j ∈ A.takeAt t)
    (h : partner i z = partner j t) : i = j ∧ z = t := by
  obtain ⟨mi,ei⟩ := A.chosen hi
  obtain ⟨mj,ej⟩ := A.chosen hj
  have eq := disjoint A.centers A.gap i mi j mj (partner i z)
    (folded ei) (h.symm ▸ folded ej)
  subst j
  exact ⟨rfl,by simpa only [exchange] using congrArg (partner i) h⟩

def children : Bins Point Point where
  bin z := (A.takeAt z).image (fun i => partner i z)
  sep := by
    intro z t y hz ht
    obtain ⟨i,hi,he⟩ := mem_image.mp hz
    obtain ⟨j,hj,hf⟩ := mem_image.mp ht
    exact (A.divided hi hj (he.trans hf.symm)).2

def records : Bins Point (ℂ × Point) where
  bin z := (A.takeAt z).image (fun i => (i,quadratic i z))
  sep := by
    intro z t y hz ht
    obtain ⟨i,hi,he⟩ := mem_image.mp hz
    obtain ⟨j,hj,hf⟩ := mem_image.mp ht
    obtain ⟨rfl,eq⟩ := Prod.mk.inj (he.trans hf.symm)
    exact injective i z t (A.chosen hi).2 (A.chosen hj).2 eq

def algorithm : Decoder Point (ℂ × Point) :=
  ⟨A.records,A.children,A.centers.card-1,by
    have H : (3:ℝ) ≤ A.centers.card := by exact_mod_cast A.many
    linarith⟩

def reads (t : Mass (ℂ × Point)) (w : Mass Point) : Prop :=
  ∀ c ∈ A.centers, ∀ z, exterior c z →
    2*t (c,quadratic c z) = w z + w (partner c z)

theorem actual (t : Mass (ℂ × Point)) (w : Mass Point) (h : A.reads t w) :
    A.algorithm.recover t = w := by
  apply Decoder.fits
  intro z
  change 2*(∑ p ∈ (A.takeAt z).image (fun i => (i,quadratic i z)), t p) =
    (A.centers.card-1)*w z + ∑ p ∈ (A.takeAt z).image (fun i => partner i z), w p
  have h₁ : Set.InjOn (fun i => (i,quadratic i z)) (A.takeAt z) :=
    fun _ _ _ _ he => (Prod.mk.inj he).1
  have h₂ : Set.InjOn (fun i => partner i z) (A.takeAt z) :=
    fun _ hi _ hj he => (A.divided hi hj he).1
  rw [sum_image h₁,sum_image h₂,mul_sum]
  have eq (i : ℂ) (hi : i ∈ A.takeAt z) := h i (A.chosen hi).1 z (A.chosen hi).2
  rw [sum_congr rfl eq,sum_add_distrib,sum_const,nsmul_eq_mul,A.take_card]

theorem robust (t u : Mass (ℂ × Point)) :
    dist (A.algorithm.recover t) (A.algorithm.recover u) ≤
      2/(A.centers.card-2:ℝ)*dist t u := by
  have h := A.algorithm.stable t u
  rw [show A.algorithm.b-1=A.centers.card-2 by change (A.centers.card:ℝ)-1-1=_; ring] at h
  exact h

end Family
end
end V88.View
