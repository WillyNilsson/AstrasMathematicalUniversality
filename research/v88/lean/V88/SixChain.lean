import V88.Interface

/-!
Parallel copies of the six ordered unequal pairs. The field of coefficients
is independent of the three colors. No restriction on the characteristic.
-/

open Finset
open Fintype (card)
open scoped Classical

noncomputable section

namespace V88.Join

def alt (s : Fin 3) (i : Bool) : Fin 3 := s + if i then 1 else 2

def rows {D : Type} (s : D → Fin 3) (i : D → Bool) (d : D) : Fin 3 :=
  alt (s d) (i d)

theorem rows_injective {D : Type} (s : D → Fin 3) : Function.Injective (rows s) := by
  have one : ∀ s i j, alt s i = alt s j → i = j := by decide
  intro i j eq
  funext d
  exact one _ _ _ (congrFun eq d)

theorem rows_spec {D : Type} (s r : D → Fin 3) :
    r ∈ Set.range (rows s) ↔ ∀ d, r d ≠ s d := by
  have one : ∀ s r, (∃ i, alt s i = r) ↔ r ≠ s := by decide
  constructor
  · rintro ⟨i,rfl⟩ d
    exact (one _ _).mp ⟨i d,rfl⟩
  intro h
  choose i hi using fun d => (one _ _).mpr (h d)
  exact ⟨i,funext hi⟩

theorem rows_unique {D : Type} : Function.Injective
    (fun s : D → Fin 3 => Set.range (rows s)) := by
  intro s t same
  change Set.range (rows s) = Set.range (rows t) at same
  funext d
  by_contra ne
  have one : ∀ a b, a ≠ b → ∃ i, alt a i = b := by decide
  obtain ⟨i,hi⟩ := one _ _ ne
  have m : rows s (fun _ => i) ∈ Set.range (rows t) := by
    rw [← same]
    exact Set.mem_range_self _
  exact (rows_spec _ _).mp m d hi

theorem six_impossible {K U Z D : Type} [Field K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup Z] [Module K Z] [Fintype D] [Nonempty D]
    (C : (D → Fin 3) × (D → Bool) → U →ₗ[K] Z)
    (L : Interface K U Z (D → Fin 3) (D → Fin 3) (D → Bool) (D → Fin 3))
    (size : Module.finrank K U = 6 ^ card D)
    (good : ∀ e, Function.Injective (C e)) : ¬ Exact rows C L := by
  intro h
  have sz : Module.finrank K U = card ((D → Fin 3) × (D → Bool)) := by
    rw [size, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, ← mul_pow]
    rfl
  let s : D → Fin 3 := fun _ => 0
  have le := h.twins sz rows_injective good s
  have one : twins rows s = {s} := by
    ext t
    simp [twins, show Set.range (rows t) = Set.range (rows s) ↔ t = s from rows_unique.eq_iff]
  rw [one, card_singleton] at le
  exact (not_lt.mpr le) (Fintype.one_lt_card_iff_nontrivial.mpr Function.nontrivial)

end V88.Join
