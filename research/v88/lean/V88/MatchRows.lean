import V88.MatchWeights

/-! Any two lists of rows. The new presentation generates exactly the
desired module if a common denominator puts the other rows in it. -/
namespace V88.Match
open Finset Submodule

variable {n : ℕ} {R V I J : Type} [CommRing R] [AddCommGroup V] [Module R V]
  (v : Weights n) (w : Weights 1) (X : I → V) (Y : J → V)

def back (w : Weights 1) (n : ℕ) (i : Slot) := n*w.a i

def joined (R : Type) [CommRing R] {V : Type} [AddCommGroup V] [Module R V]
    (a b : Slot → ℕ) (X : I → V) (Y : J → V) :
    (Slot × I) ⊕ (Slot × J) → V :=
  Sum.elim (fun p => (a p.1:R) • X p.2) (fun p => (b p.1:R) • Y p.2)

theorem rows (hd : ∀ j, (n:R) • Y j ∈ span R (Set.range X)) :
    span R (Set.range (joined R v.a (back w n) X Y)) = span R (Set.range X) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨(⟨i,k⟩|⟨i,j⟩),rfl⟩
    · exact (span R (Set.range X)).smul_mem _ (subset_span (Set.mem_range_self k))
    change (↑(n*w.a i):R) • Y j ∈ _
    rw [Nat.cast_mul,mul_comm,mul_smul]
    exact (span R (Set.range X)).smul_mem _ (hd j)
  apply span_le.mpr
  rintro _ ⟨k,rfl⟩
  let Z := joined R v.a (back w n) X Y
  let S := span R (Set.range Z)
  have h (i : Slot) : (v.a i : R) • X k ∈ S :=
    subset_span (Set.mem_range_self (Sum.inl (i,k)) (f := Z))
  have p := S.sub_mem (h (1,true)) (h (0,true))
  rw [v.next, v.unit,Nat.cast_add,Nat.cast_one,add_smul,one_smul,add_comm,add_sub_cancel_right] at p
  exact p

theorem equal (v : Weights n) (w : Weights 1) {r : ℕ}
    (h : r = 1 ∨ r = 2 ∨ r = 3) :
    (∑ i, v.a i ^ r) = ∑ i, back w n i ^ r := by
  simp only [back,mul_pow,← mul_sum]
  rcases h with rfl|rfl|rfl
  · simp only [pow_one,v.mass,w.mass]
    ring
  · rw [v.energy,w.energy]
    ring
  · rw [v.third,w.third]
    ring

end V88.Match
