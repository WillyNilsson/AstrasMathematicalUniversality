import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-! Integer combinations with controlled total absolute coefficient.
The row index set can have repeated values under the map u. -/
namespace V88.Short
open Finset
open scoped Classical
noncomputable section

variable {X G : Type} [Fintype X] [AddCommGroup G] (u : X → G)

def Valid (T : Finset X) (b : ℕ) (a : X → ℤ) : Prop :=
  (∀ x, x ∉ T → a x = 0) ∧ (∑ x, |a x|) ≤ b

def ball (T : Finset X) (b : ℕ) : Finset G :=
  ((Fintype.piFinset (fun _ : X => Finset.Icc (-(b:ℤ)) (b:ℤ))).filter (Valid T b)).image
    (fun a => ∑ x, a x • u x)

variable {T S : Finset X} {b c : ℕ} {g h : G}

theorem mem : g ∈ ball u T b ↔
    ∃ a : X → ℤ, Valid T b a ∧ ∑ x, a x • u x = g := by
  constructor
  · intro hg
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hg
    exact ⟨a,(Finset.mem_filter.mp ha).2,he⟩
  · rintro ⟨a,ha,he⟩
    refine Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨?_,ha⟩,he⟩
    apply Fintype.mem_piFinset.mpr
    intro x
    rw [Finset.mem_Icc,← abs_le]
    exact (Finset.single_le_sum (f := fun x => |a x|)
      (fun x _ => abs_nonneg _) (mem_univ x)).trans ha.2

theorem nonempty (T : Finset X) (b : ℕ) : (ball u T b).Nonempty :=
  ⟨0,(mem u).mpr ⟨0,by simp [Valid],by simp⟩⟩

theorem grow (hT : T ⊆ S) (hle : b ≤ c) : ball u T b ⊆ ball u S c := by
  intro g hg
  obtain ⟨a,⟨hs,ha⟩,he⟩ := (mem u).mp hg
  exact (mem u).mpr ⟨a,⟨fun x hn => hs x (mt (@hT x) hn),ha.trans (by exact_mod_cast hle)⟩,he⟩

theorem singleton {x : X} (hx : x ∈ T) (j : ℕ) (hj : j ≤ b) :
    (j:ℤ) • u x ∈ ball u T b := by
  refine (mem u).mpr ⟨Pi.single x (j:ℤ),⟨?_,?_⟩,?_⟩
  · intro y hy
    exact Pi.single_eq_of_ne (show y ≠ x from fun he => hy (he.symm ▸ hx)) _
  · rw [Finset.sum_eq_single x]
    · simpa only [Pi.single_eq_same,abs_of_nonneg (Int.natCast_nonneg j)]
        using (show (j:ℤ) ≤ b by exact_mod_cast hj)
    · intro y _ hne
      rw [Pi.single_eq_of_ne hne,abs_zero]
    · simp
  · rw [Finset.sum_eq_single x]
    · rw [Pi.single_eq_same]
    · intro y _ hne
      rw [Pi.single_eq_of_ne hne,zero_smul]
    · simp

theorem add (hg : g ∈ ball u T b) (hh : h ∈ ball u T c) : g+h ∈ ball u T (b+c) := by
  obtain ⟨a,⟨hs,ha⟩,rfl⟩ := (mem u).mp hg
  obtain ⟨d,⟨ht,hd⟩,rfl⟩ := (mem u).mp hh
  refine (mem u).mpr ⟨a+d,⟨fun x hn => by simp [hs x hn,ht x hn],?_⟩,?_⟩
  · simp only [Pi.add_apply,Nat.cast_add]
    refine (Finset.sum_le_sum (fun x _ => abs_add_le (a x) (d x))).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add ha hd
  · simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem sub (hg : g ∈ ball u T b) (hh : h ∈ ball u T c) : g-h ∈ ball u T (b+c) := by
  obtain ⟨a,⟨hs,ha⟩,rfl⟩ := (mem u).mp hg
  obtain ⟨d,⟨ht,hd⟩,rfl⟩ := (mem u).mp hh
  refine (mem u).mpr ⟨a-d,⟨fun x hn => by simp [hs x hn,ht x hn],?_⟩,?_⟩
  · simp only [Pi.sub_apply,Nat.cast_add]
    refine (Finset.sum_le_sum (fun x _ => abs_sub (a x) (d x))).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add ha hd
  · simp only [Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]

end
end V88.Short
