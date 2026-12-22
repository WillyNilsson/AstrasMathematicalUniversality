import V88.DemandColor
import Mathlib.Basic.Real.Basic

/-! A fractional covering by independent sets of total weight m
gives m disjoint independent lists. At full size these are bases. -/
namespace V88.Demand
open Finset Module
noncomputable section

variable (K : Type) [Field K] {V ι : Type} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (v : ι → V) (m : ℕ)

theorem sub_count [DecidableEq ι] {s t : Finset ι}
    (hs : LinearIndependent K (fun i : s => v i)) :
    (s ∩ t).card ≤ finrank K (columns K v t) := by
  classical
  let f : ↥(s ∩ t) → ↥s := fun i => ⟨i.val,(mem_inter.mp i.property).1⟩
  let y : ↥(s ∩ t) → columns K v t := fun i =>
    ⟨v i, in_space K (mem_inter.mp i.property).2 (Set.mem_singleton _)⟩
  have he : LinearIndependent K y := by
    apply LinearIndependent.of_comp (columns K v t).subtype
    exact hs.comp f (fun _ _ h => Subtype.ext (congrArg (fun z : s => z.val) h))
  simpa only [Fintype.card_coe] using he.fintype_card_le_finrank

variable {κ : Type} [Fintype κ] [DecidableEq ι]

theorem fractional (S : κ → Finset ι) (w : κ → ℝ)
    (pos : ∀ a, 0 ≤ w a) (total : ∑ a, w a = m)
    (cover : ∀ i, 1 ≤ ∑ a, if i ∈ S a then w a else 0)
    (ind : ∀ a, LinearIndependent K (fun i : S a => v i)) (s : Finset ι) :
    s.card ≤ m * finrank K (columns K v s) := by
  have e (a : κ) : (∑ i ∈ s, if i ∈ S a then w a else 0) =
      w a * ((S a ∩ s).card : ℝ) := by
    rw [← sum_filter, sum_const, filter_mem_eq_inter, inter_comm]
    simp [mul_comm]
  have z : (s.card : ℝ) ≤ (m : ℝ) * finrank K (columns K v s) := by
    calc
      _ = ∑ _i ∈ s, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ s, ∑ a, if i ∈ S a then w a else 0 := sum_le_sum fun i _ => cover i
      _ = ∑ a, w a * ((S a ∩ s).card : ℝ) := by rw [sum_comm]; simp_rw [e]
      _ ≤ ∑ a, w a * (finrank K (columns K v s) : ℝ) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (by exact_mod_cast sub_count K v (t := s) (ind a)) (pos a)
      _ = _ := by rw [← sum_mul, total]
  exact_mod_cast z

variable [Fintype ι]

omit [DecidableEq ι] in
lemma sizes (c : ι → Fin m)
    (hc : ∀ j, LinearIndependent K (fun i : {i // c i = j} => v i))
    (h : Fintype.card ι = m * finrank K V) (j : Fin m) :
    Fintype.card {i // c i = j} = finrank K V := by
  have ha (l : Fin m) := (hc l).fintype_card_le_finrank
  have he : ∑ l : Fin m, Fintype.card {i // c i = l} = m * finrank K V := by
    simpa [h] using Fintype.sum_fiberwise c (fun _ => (1:ℕ))
  by_contra hn
  have lt := sum_lt_sum (s := univ) (f := fun l => Fintype.card {i // c i = l})
    (g := fun _ => finrank K V) (fun l _ => ha l)
    ⟨j,mem_univ _,lt_of_le_of_ne (ha j) hn⟩
  rw [he] at lt
  simp at lt

theorem pack (S : κ → Finset ι) (w : κ → ℝ)
    (pos : ∀ a, 0 ≤ w a) (total : ∑ a, w a = m)
    (cover : ∀ i, 1 ≤ ∑ a, if i ∈ S a then w a else 0)
    (ind : ∀ a, LinearIndependent K (fun i : S a => v i))
    (h : Fintype.card ι = m * finrank K V) :
    ∃ c : ι → Fin m, ∀ j, LinearIndependent K (fun i : {i // c i = j} => v i) ∧
      Submodule.span K (Set.range (fun i : {i // c i = j} => v i)) = ⊤ := by
  obtain ⟨c,hc⟩ := color K v m (fractional K v m S w pos total cover ind)
  exact ⟨c,fun j => ⟨hc j,(hc j).span_eq_top_of_card_eq_finrank' (sizes K v m c hc h j)⟩⟩

end
end V88.Demand
