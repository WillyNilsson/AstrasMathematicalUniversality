import V87.Binning

/-!
For each decoding step the only available input to the encoder is
the local symbol. The competitors can depend on the entire word.
Simultaneous decoding is exact on at least half the supplied words.
-/

open Finset Real Discrete
open scoped Classical BigOperators

noncomputable section

namespace V87.Spread

variable {X A B : Type} [Fintype A] [Fintype B] [Nonempty B]

def bad (f : X → A) (other : X → Finset A) (r : A → B) (x : X) :=
  ∃ a ∈ other x, r (f x) = r a

private theorem point (f : X → A) (other : X → Finset A) (x : X)
    (exc : f x ∉ other x) :
    (𝔼 r : (A → B), if bad f other r x then (1:ℝ) else 0)
    ≤ (other x).card * (1 / (Fintype.card B : ℝ)) := by
  calc
    _ ≤ 𝔼 r : (A → B), ∑ a ∈ other x, if r (f x) = r a then (1:ℝ) else 0 := by
      apply expect_le_expect
      intro r _
      split
      · next h =>
        obtain ⟨a, ha, e⟩ := h
        have le := single_le_sum (s := other x)
          (f := fun b => if r (f x) = r b then (1:ℝ) else 0)
          (fun b _ => by split <;> norm_num) ha
        rwa [ite_eq_left e] at le
      · exact sum_nonneg fun _ _ => by split <;> norm_num
    _ = _ := by
      rw [expect_sum_comm]
      rw [sum_congr rfl (g := fun _ => 1 / (Fintype.card B : ℝ))
        (fun a ha => bin_collision (ι := B) (show a ≠ f x from ne_of_mem_of_not_mem ha exc))]
      simp

theorem single (B : Type) [Fintype B] [Nonempty B] (s : Finset X)
    (f : X → A) (other : X → Finset A) (m : ℕ)
    (exc : ∀ x ∈ s, f x ∉ other x)
    (room : ∀ x ∈ s, m * (other x).card ≤ Fintype.card B) :
    ∃ r : A → B, m * (s.filter (bad f other r)).card ≤ s.card := by
  have bound : (𝔼 r : (A → B), (m:ℝ) *
      ∑ x ∈ s, if bad f other r x then (1:ℝ) else 0) ≤ s.card := by
    rw [← mul_expect, expect_sum_comm, mul_sum]
    refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) ?_) (by simp)
    intro x hx
    refine (mul_le_mul_of_nonneg_left (point (B := B) f other x (exc x hx))
      (Nat.cast_nonneg m)).trans ?_
    rw [← mul_assoc, ← div_eq_mul_one_div, div_le_one (by positivity)]
    exact_mod_cast room x hx
  obtain ⟨r, _, le⟩ := exists_le_of_expect_le univ_nonempty bound
  rw [← sum_filter] at le
  refine ⟨r, ?_⟩
  simp at le
  exact_mod_cast le

variable {I : Type} [Fintype I]

theorem half (s : Finset X) {U D : I → Type} [∀ i, Fintype (U i)]
    [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] (f : ∀ i, X → U i)
    (other : ∀ i, X → Finset (U i))
    (exc : ∀ i, ∀ x ∈ s, f i x ∉ other i x)
    (room : ∀ i, ∀ x ∈ s, 2 * Fintype.card I * (other i x).card ≤ Fintype.card (D i)) :
    ∃ (r : ∀ i, U i → D i) (g : Finset X), g ⊆ s ∧ s.card ≤ 2 * g.card ∧
      ∀ x ∈ g, ∀ i, ∀ y ∈ other i x, r i (f i x) ≠ r i y := by
  choose r hr using fun i => single (D i) s (f i) (other i) (2 * Fintype.card I)
    (exc i) (room i)
  let t (i : I) := s.filter (bad (f i) (other i) (r i))
  let u := univ.biUnion t
  refine ⟨r, s \ u, sdiff_subset, ?_, ?_⟩
  · have sub : u ⊆ s := by
      exact biUnion_subset.2 fun i _ => filter_subset _ _
    have count : 2 * u.card ≤ s.card := by
      cases isEmpty_or_nonempty I with
      | inl h => simp [u]
      | inr h =>
        apply le_of_mul_le_mul_left _ (Fintype.card_pos (α := I))
        calc
          _ = 2 * Fintype.card I * u.card := by ring
          _ ≤ 2 * Fintype.card I * ∑ i, (t i).card :=
            Nat.mul_le_mul_left _ card_biUnion_le
          _ = ∑ i, 2 * Fintype.card I * (t i).card := mul_sum ..
          _ ≤ ∑ _ : I, s.card := sum_le_sum fun i _ => hr i
          _ = _ := by simp
    rw [card_sdiff_of_subset sub]
    omega
  · intro x hx i y hy eq
    obtain ⟨hs, hu⟩ := mem_sdiff.mp hx
    exact hu (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hs, y, hy, eq⟩⟩)


/-- The codes can be reused on disjoint portions of the input.
Only linearly many portions are needed on fixed-alphabet words. -/
theorem cover (s : Finset X) {U D : I → Type} [∀ i, Fintype (U i)]
    [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] (f : ∀ i, X → U i)
    (other : ∀ i, X → Finset (U i))
    (exc : ∀ i, ∀ x ∈ s, f i x ∉ other i x)
    (room : ∀ i, ∀ x ∈ s, 2 * Fintype.card I * (other i x).card ≤ Fintype.card (D i))
    (n : ℕ) (large : s.card < 2 ^ n) :
    ∃ r : Fin n → ∀ i, U i → D i, ∀ x ∈ s, ∃ t, ∀ i,
      ∀ y ∈ other i x, r t i (f i x) ≠ r t i y := by
  induction n generalizing s with
  | zero =>
    have e : s = ∅ := card_eq_zero.mp (by simpa using large)
    exact ⟨Fin.elim0, by simp [e]⟩
  | succ n ih =>
    obtain ⟨r, g, sub, big, ok⟩ := half (D := D) s f other exc room
    have fewer : (s \ g).card < 2 ^ n := by
      rw [card_sdiff_of_subset sub]
      rw [pow_succ] at large
      omega
    obtain ⟨rest, good⟩ := ih (s \ g)
      (fun i x hx => exc i x (mem_sdiff.mp hx).1)
      (fun i x hx => room i x (mem_sdiff.mp hx).1) fewer
    refine ⟨Fin.cons r rest, fun x hx => ?_⟩
    by_cases inside : x ∈ g
    · exact ⟨0, by simpa using ok x inside⟩
    obtain ⟨k, hk⟩ := good x (mem_sdiff.mpr ⟨hx, inside⟩)
    exact ⟨k.succ, by simpa using hk⟩

end V87.Spread
