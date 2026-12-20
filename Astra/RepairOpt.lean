module

public import Astra.Nested

/-!
# The asymptotically least number of repair bits in the core class model

The minimum below is over arbitrary exact covers of the specified price
contained in a single open-neighborhood class per tail. The class need
not be linear or the same in different slices. No corresponding lower
bound for unrestricted covers is asserted.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Filter Topology
open scoped Classical
noncomputable section

variable {m n l j k : ℕ}

def tailsFor (m : ℕ) := {l : ℕ | ClassCover m (m+l)}

def minTail (m : ℕ) := sInf (tailsFor m)

theorem tailLower (ok : (tailsFor m).Nonempty) (fit : k^2 ≤ m) : k ≤ minTail m := by
  have p := ((Nat.sInf_mem ok : ClassCover m (m+minTail m))).loss
  rw [Nat.add_sub_cancel_left] at p
  by_contra! h
  change m ≤ minTail m*(minTail m+1) at p
  have e : minTail m*(minTail m+1) < k*k :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : minTail m+1 ≤ k))
      (Nat.mul_lt_mul_of_pos_right h (by omega))
  rw [sq] at fit
  exact e.not_ge (fit.trans p)

theorem squareCover (j : ℕ) :
    ClassCover ((prepBase j)^2) ((prepBase j)^2 + (prepLength j-2)) := by
  have p : 0 < 3*2^j := by positivity
  have q : 0 < prepBase j := by unfold prepBase;positivity
  have eq : prepBase (2*j+1) = (prepBase j)^2 := by
    unfold prepBase
    rw [←pow_mul,show 2*(2*j+1)+2=(2*j+2)*2 by ring]
  have c := (recursiveColors j).2
  rw [show 4*j+3=2*(2*j+1)+1 by omega,show prepLength j-1=prepLength j-2+1 by
    unfold prepLength;omega] at c
  rw [←eq]
  exact (c.nest le_rfl).1

theorem minTailSquare (j : ℕ) :
    prepBase j ≤ minTail ((prepBase j)^2) ∧
      minTail ((prepBase j)^2) ≤ prepBase j + 3*2^j-2 := by
  have hit : prepLength j-2 ∈ tailsFor ((prepBase j)^2) := squareCover j
  exact ⟨tailLower ⟨_,hit⟩ le_rfl,Nat.sInf_le hit⟩

theorem tailHit (h : ClassCover m n) (e : m+l=n) : l ∈ tailsFor m := by
  change ClassCover m (m+l)
  rw [e];exact h

theorem minTail1024 : 32 ≤ minTail 1024 ∧ minTail 1024 ≤ 40 := by
  have hit : 40 ∈ tailsFor 1024 := tailHit smaller1064.1 rfl
  exact ⟨tailLower ⟨_,hit⟩ (by decide),Nat.sInf_le hit⟩

theorem minTail65536 : 256 ≤ minTail 65536 ∧ minTail 65536 ≤ 275 := by
  have hit : 275 ∈ tailsFor 65536 := tailHit nested65811.1 rfl
  exact ⟨tailLower ⟨_,hit⟩ (by decide),Nat.sInf_le hit⟩

theorem minTail1048576 : 1024 ≤ minTail 1048576 ∧ minTail 1048576 ≤ 1063 := by
  have hit : 1063 ∈ tailsFor 1048576 := tailHit nested1049639.1 rfl
  exact ⟨tailLower ⟨_,hit⟩ (by decide),Nat.sInf_le hit⟩

theorem minTailLimit :
    Tendsto (fun j => (minTail ((prepBase j)^2):ℝ)/prepBase j) atTop (𝓝 1) := by
  have lim : Tendsto (fun j : ℕ => 1 + (1:ℝ)/2^j) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_div_atTop 1)
  apply tendsto_const_nhds.squeeze lim
  · intro j
    have pos : 0 < (prepBase j:ℝ) := by unfold prepBase;positivity
    apply (le_div_iff₀ pos).mpr
    rw [one_mul]
    exact_mod_cast (minTailSquare j).1
  intro j
  have pos : 0 < (prepBase j:ℝ) := by unfold prepBase;positivity
  have h : (minTail ((prepBase j)^2):ℝ) ≤ prepBase j+3*2^j := by
    exact_mod_cast (minTailSquare j).2.trans (Nat.sub_le _ _)
  have e : (prepBase j:ℝ)=4*((2:ℝ)^j)^2 := by
    unfold prepBase
    push_cast
    rw [show 2*j+2=j*2+2 by ring,pow_add,pow_mul]
    ring
  apply (div_le_iff₀ pos).mpr
  apply h.trans
  rw [e]
  field_simp
  nlinarith

end
end Astra.Hamming
