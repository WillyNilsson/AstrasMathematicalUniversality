import V87.Binning

/-!
Repairing the bin counts. A permutation within each fibre of the side
information makes the output exactly uniform and independent of that information.
The lost fraction is at most the excess above the uniform capacities.
-/

open Function Discrete Finset
open scoped Classical BigOperators

namespace V87

variable {α β Ω ι : Type} [Fintype Ω]

private theorem optimal_swap (g : Ω → β) (want give : Ω → ι) :
    ∃ π : Equiv.Perm Ω, (∀ x, g (π x) = g x) ∧
      ∀ x y, g x = g y → give (π x) ≠ want x → give (π y) = want x →
        give (π y) = want y := by
  let G : Finset (Equiv.Perm Ω) := {σ : Equiv.Perm Ω | ∀ x, g (σ x) = g x}
  let good := fun (σ : Equiv.Perm Ω) => univ.filter fun x => give (σ x) = want x
  have hG : G.Nonempty := ⟨Equiv.refl _, by simp [G]⟩
  obtain ⟨π, hπ, best⟩ := exists_max_image G (fun σ => #(good σ)) hG
  have keep : ∀ x, g (π x) = g x := (mem_filter.mp hπ).2
  refine ⟨π, keep, ?_⟩
  intro x y same bad hits
  by_contra wrong
  let σ := (Equiv.swap x y).trans π
  have ok : σ ∈ G := by
    refine mem_filter.mpr ⟨mem_univ _, fun z => ?_⟩
    change g (π _) = _
    rw [keep]
    by_cases h : z = x
    · simp [h, same]
    by_cases k : z = y
    · simp [k, same]
    rw [Equiv.swap_apply_of_ne_of_ne h k]
  have sub : good π ⊆ good σ := by
    intro z hz
    have eq := (mem_filter.mp hz).2
    have hx : z ≠ x := fun e => bad (e ▸ eq)
    have hy : z ≠ y := fun e => wrong (e ▸ eq)
    exact mem_filter.mpr ⟨mem_univ _, by simpa [σ, Equiv.swap_apply_of_ne_of_ne hx hy] using eq⟩
  have strict : good π ⊂ good σ := (ssubset_iff_of_subset sub).mpr
    ⟨x, mem_filter.mpr ⟨mem_univ _, by simpa [σ] using hits⟩, fun h => bad (mem_filter.mp h).2⟩
  exact (not_lt_of_ge (best σ ok)) (card_lt_card strict)

variable [Fintype ι] [Nonempty ι]

omit [Fintype Ω] [Nonempty ι] in
private theorem error_le_excess {s : Finset Ω} {b u : Ω → ι}
    (cap : ∀ j, s.prob (u · = j) = 1 / Fintype.card ι)
    (opt : ∀ x ∈ s, ∀ y ∈ s, u x ≠ b x → u y = b x → u y = b y) :
    s.prob (fun x => u x ≠ b x) ≤ excess s b := by
  have eq : s.prob (fun x => u x ≠ b x) =
      ∑ j, s.prob (fun x => b x = j ∧ u x ≠ b x) := by
    simp only [prob_eq_expect, ← expect_sum_comm]
    apply expect_congr rfl
    intro x _
    rw [sum_eq_single (b x)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [eq]
  refine sum_le_sum fun j _ => ?_
  by_cases h : ∃ x ∈ s, b x = j ∧ u x ≠ b x
  · obtain ⟨x, hx, rfl, wrong⟩ := h
    apply le_trans _ (le_max_left _ _)
    rw [← cap (b x), prob_eq_expect, prob_eq_expect, prob_eq_expect, ← expect_sub_distrib]
    apply expect_le_expect
    intro y hy
    specialize opt x hx y hy wrong
    split_ifs <;> grind
  · rw [prob_eq_zero_iff.mpr (by push Not at h; grind)]
    exact le_max_right _ _

/-- The extra uniform factor permits an exact equal split in each fibre. -/
theorem repair (b : Ω → ι) (g : Ω → β) :
    ∃ π : Equiv.Perm (Ω × ι), (∀ x, g (π x).1 = g x.1) ∧
      univ.prob (fun x => (π x).2 ≠ b x.1) ≤ 𝔼 w, excess (univ.fibre g w) b := by
  let G := fun x : Ω × ι => g x.1
  let B := fun x : Ω × ι => b x.1
  obtain ⟨π, keep, opt⟩ := optimal_swap G B Prod.snd
  refine ⟨π, keep, ?_⟩
  let u := fun x => (π x).2
  have bound (z : Ω × ι) :
      (univ.fibre G z).prob (fun x => u x ≠ B x) ≤ excess (univ.fibre g z.1) b := by
    let s := univ.fibre G z
    have row : s = (univ.fibre g z.1) ×ˢ (univ : Finset ι) := by
      ext x; simp [s, G]
    have cap (j : ι) : s.prob (u · = j) = 1 / Fintype.card ι := by
      calc
        s.prob (u · = j) = s.prob (fun x => x.2 = j) := by
          simp only [prob_eq_expect, expect_eq_sum_div_card]
          congr 1
          refine sum_bij (fun x _ => π x) (by simp [s, keep])
            (fun _ _ _ _ h => π.injective h) ?_ (fun _ _ => rfl)
          intro y hy
          refine ⟨π.symm y, ?_, π.apply_symm_apply _⟩
          simpa [s, ← keep (π.symm y)] using hy
        _ = univ.prob (· = j) := by
          rw [row]; exact prob_product_snd (fibre_nonempty (mem_univ _)) (· = j)
        _ = _ := by simp [prob_eq_expect, expect_eq_sum_div_card]
    refine (error_le_excess (b := B) cap fun x hx y hy =>
      opt x y ((mem_fibre.mp hx).2.trans (mem_fibre.mp hy).2.symm)).trans_eq ?_
    unfold excess
    rw [row]
    exact sum_congr rfl fun j _ => by
      have eq := prob_product_fst (s := univ.fibre g z.1)
        (univ_nonempty (α := ι)) (b · = j)
      simp only [B, eq]
  have avg := expect_le_expect (s := univ) (fun z _ => bound z)
  rw [expect_prob_fibre G (fun _ x => u x ≠ B x),
    ← univ_product_univ, expect_product] at avg
  simpa [u, B] using avg

end V87
