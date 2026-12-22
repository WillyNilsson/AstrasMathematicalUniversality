import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! Loss from adding several items together. All lists have a common
anchor already included in the price. An item can itself be a block.
The scalar hypotheses do not presume a representation by cuts. -/

noncomputable section

namespace V88.Profiles

open Finset
open scoped Classical

variable {ι : Type} (P : Finset ι → ℝ)

def gain (X Y : Finset ι) : ℝ := P (X ∪ Y) - P X

def Diminishes : Prop :=
  ∀ ⦃X X' : Finset ι⦄, X ⊆ X' → ∀ Y, gain P X' Y ≤ gain P X Y

def overlap (X Y Z : Finset ι) : ℝ := gain P X Y - gain P (X ∪ Z) Y

def supplies (X Y : Finset ι) : Prop := ∀ U, P (U ∪ X ∪ Y) = P (U ∪ X)

theorem swap (X Y Z : Finset ι) : overlap P X Y Z = overlap P X Z Y := by
  unfold overlap gain
  rw [union_right_comm X Z Y]
  ring

variable {P} (hd : Diminishes P)

include hd

theorem overlap_nonneg (X Y Z : Finset ι) : 0 ≤ overlap P X Y Z :=
  sub_nonneg.mpr (hd subset_union_left Y)

theorem stronger_right (X Y : Finset ι) {Z W : Finset ι} (h : supplies P W Z) :
    overlap P X Y Z ≤ overlap P X Y W := by
  have he : gain P (X ∪ W ∪ Z) Y = gain P (X ∪ W) Y := by
    unfold gain
    rw [union_right_comm (X ∪ W) Z Y, union_right_comm X W Y, h, h]
  have incl : X ∪ Z ⊆ X ∪ W ∪ Z :=
    union_subset_union (subset_union_left) (Subset.refl _)
  have := hd incl Y
  rw [he] at this
  exact sub_le_sub_left this _

theorem stronger (X : Finset ι) {Y Z V W : Finset ι}
    (hy : supplies P V Y) (hz : supplies P W Z) :
    overlap P X Y Z ≤ overlap P X V W := by
  apply (stronger_right hd _ _ hz).trans
  rw [swap _ X Y W, swap _ X V W]
  exact stronger_right hd _ _ hy

theorem nearer {A B : Finset ι} (h : A ⊆ B)
    {Y Z : Finset ι} (hs : supplies P Y Z) :
    gain P B Y - gain P B Z ≤ gain P A Y - gain P A Z := by
  have hx (U : Finset ι) : gain P U Y - gain P U Z = gain P (U ∪ Z) Y := by
    unfold gain
    rw [union_right_comm U Z Y, hs]
    ring
  rw [hx, hx]
  exact hd (union_subset_union h (Subset.refl Z)) Y

omit hd in
theorem combine {Y Z V W : Finset ι} (hy : supplies P V Y) (hz : supplies P W Z) :
    supplies P (V ∪ W) (Y ∪ Z) := by
  intro U
  rw [← union_assoc, ← union_assoc, union_right_comm U V W, union_right_comm (U ∪ W ∪ V) Y Z,
    union_right_comm (U ∪ W) V Z, hy (U ∪ W ∪ Z)]
  rw [union_right_comm (U ∪ W) Z V, union_right_comm U W V, hz (U ∪ V)]

variable {α : Type} (items : α → Finset ι)

def pile : List α → Finset ι
  | [] => ∅
  | a::l => items a ∪ pile l

def error (P : Finset ι → ℝ) (X : Finset ι) (l : List α) : ℝ :=
  (l.map (fun a => gain P X (items a))).sum - gain P X (pile items l)

omit hd in
theorem step (X : Finset ι) (a : α) (l : List α) :
    error items P X (a::l) = error items P X l + overlap P X (items a) (pile items l) := by
  simp only [error, List.map_cons, List.sum_cons, pile, overlap, gain]
  rw [← union_assoc, union_right_comm X (items a)]
  ring

theorem error_nonneg (X : Finset ι) (l : List α) : 0 ≤ error items P X l := by
  induction l with
  | nil => simp [error, gain, pile]
  | cons a l ih =>
    rw [step]
    exact add_nonneg ih (overlap_nonneg hd X _ _)

theorem compare (strong : α → Finset ι) (h : ∀ a, supplies P (strong a) (items a))
    (X : Finset ι) (l : List α) : error items P X l ≤ error strong P X l := by
  have aux (s : List α) : supplies P (pile strong s) (pile items s) := by
    induction s with
    | nil => intro U; simp [pile]
    | cons a s ih => exact combine (h a) ih
  induction l with
  | nil => simp [error, pile]
  | cons a l ih =>
    rw [step, step]
    exact add_le_add ih (stronger hd X (h a) (aux l))

end V88.Profiles
