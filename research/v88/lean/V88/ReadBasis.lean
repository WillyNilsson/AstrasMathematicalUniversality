import V88.RankSum
import V88.AscentIdeal

/-! Independent columns encode a box of inputs. A spanning set
of rows suffices to tell all the outputs apart. -/
namespace V88.ReadRank
open Finset Submodule Matrix
noncomputable section

variable {R C : Type} [Fintype C]

def liftQ (M : Matrix R C ℤ) : Matrix R C ℚ := Matrix.of fun i j => M i j

theorem basis {V I : Type} [AddCommGroup V] [Module ℚ V] [Fintype I] (v : I → V) :
    ∃ (J : Type) (_ : Fintype J) (e : J → I),
      Function.Injective e ∧ Fintype.card J = Module.finrank ℚ (span ℚ (Set.range v)) ∧
      span ℚ (Set.range (v ∘ e)) = span ℚ (Set.range v) ∧ LinearIndependent ℚ (v ∘ e) := by
  obtain ⟨J,e,inj,eq,li⟩ := exists_linearIndependent' ℚ v
  let : Fintype J := Fintype.ofInjective e inj
  exact ⟨J,inferInstance,e,inj,by rw [← eq,finrank_span_eq_card li],eq,li⟩

theorem cols (M : Matrix R C ℤ) :
    ∃ (J : Type) (_ : Fintype J) (e : J → C),
      Function.Injective e ∧ Fintype.card J = (liftQ M).rank ∧
      ∀ a : J → ℤ, (∀ i, ∑ j, M i (e j) * a j = 0) → ∀ j, a j = 0 := by
  obtain ⟨J,inst,e,inj,card,_,li⟩ := basis (liftQ M).col
  refine ⟨J,inst,e,inj,by rw [rank_eq_finrank_span_cols]; exact card,?_⟩
  intro a zero j
  have eq : ∑ j, (a j:ℚ) • ((liftQ M).col ∘ e) j = 0 := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    change (∑ j, (a j:ℚ) * (M i (e j):ℚ)) = 0
    simpa [mul_comm] using congrArg (Int.cast : ℤ → ℚ) (zero i)
  exact_mod_cast Fintype.linearIndependent_iff.mp li _ eq j

variable [Fintype R]

theorem rows (M : Matrix R C ℤ) :
    ∃ (I : Type) (_ : Fintype I) (f : I → R),
      Fintype.card I = (liftQ M).rank ∧
      ∀ (J : Type) [Fintype J] (e : J → C) (a : J → ℤ),
        (∀ i, ∑ j, M (f i) (e j) * a j = 0) → ∀ i, ∑ j, M i (e j) * a j = 0 := by
  obtain ⟨I,inst,f,_,card,eq,_⟩ := basis (liftQ M).row
  refine ⟨I,inst,f,by rw [rank_eq_finrank_span_row]; exact card,?_⟩
  intro J _ e a h i
  have mem : (liftQ M).row i ∈ span ℚ (Set.range ((liftQ M).row ∘ f)) := by
    rw [eq]
    exact subset_span (Set.mem_range_self i)
  have gen : ∑ j, (liftQ M).row i (e j) * (a j:ℚ) = 0 := by
    refine Submodule.span_induction (p := fun v _ => ∑ j, v (e j) * (a j:ℚ) = 0)
      ?_ ?_ ?_ ?_ mem
    · intro x hx
      obtain ⟨b,rfl⟩ := hx
      change ∑ j, (M (f b) (e j):ℚ) * (a j:ℚ) = 0
      exact_mod_cast h b
    · simp
    · intro x y _ _ hx hy
      simp only [Pi.add_apply,add_mul,sum_add_distrib,hx,hy,add_zero]
    · intro b x _ hx
      simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,hx,mul_zero]
  simp only [liftQ,Matrix.row,Matrix.of_apply] at gen
  exact_mod_cast gen

end
end V88.ReadRank
