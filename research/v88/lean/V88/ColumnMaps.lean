import V88.ReducePowers

/-! The local shear is a single matrix with entries in the coefficient
ring, even if the columns become identical in its residue field. -/

namespace V88.Readings

open Submodule
open scoped Classical

variable {A R : Type} [CommRing R] (W : A → R) [Fintype A]

local notation "Ix" => Fin (Fintype.card A) × Fin (Fintype.card A)

theorem power_copy :
    ∃ M : Matrix (Ix) (Fin (Fintype.card A)) R, ∀ a : A, ∀ k : Ix,
      (M.mulVec (fun i => W a ^ i.val)) k = monoPair W k (a,a) := by
  let V : Fin (Fintype.card A) → A → R := fun i a => W a ^ i.val
  have hc (k : Ix) :
      ∃ c : Fin (Fintype.card A) → R, ∑ i, c i • V i = fun a => monoPair W k (a,a) := by
    apply (mem_span_range_iff_exists_fun R).mp
    have hr := reduce_all W id (span R (Set.range V)) (fun _ => 1)
      (by
        intro j hj
        simp only [one_mul]
        exact subset_span ⟨⟨j,hj⟩,rfl⟩) (k.1.val+k.2.val)
    simpa only [one_mul,id_eq,pow_add,monoPair] using hr
  choose M hM using hc
  refine ⟨Matrix.of M,?_⟩
  intro a k
  have ht := congrFun (hM k) a
  rw [Finset.sum_apply] at ht
  exact ht

variable [Add A] (c : R)
  (hadd : ∀ a b : A, W (a+b) = W a + W b + c*W a*W b)

include hadd in
theorem in_shear (i j k : ℕ) :
    (fun a : A × A => W a.1^i*W a.2^j*W (a.1+a.2)^k) ∈ pairs W := by
  induction k generalizing i j with
  | zero => simpa only [pow_zero,mul_one] using in_pairs W i j
  | succ k ih =>
    have he :
        (fun a : A × A => W a.1^i*W a.2^j*W (a.1+a.2)^(k+1)) =
        (fun a : A × A => W a.1^(i+1)*W a.2^j*W (a.1+a.2)^k) +
        (fun a : A × A => W a.1^i*W a.2^(j+1)*W (a.1+a.2)^k) +
        c • (fun a : A × A => W a.1^(i+1)*W a.2^(j+1)*W (a.1+a.2)^k) := by
      funext a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
      rw [hadd]
      ring
    rw [he]
    exact (pairs W).add_mem ((pairs W).add_mem (ih _ _) (ih _ _))
      ((pairs W).smul_mem _ (ih _ _))

include hadd in
theorem power_shear :
    ∃ M : Matrix (Ix) (Ix) R, ∀ a b : A, ∀ k : Ix,
      (M.mulVec (fun i => monoPair W i (a,b))) k = monoPair W k (a,a+b) := by
  have hc (k : Ix) :
      ∃ z : (Ix) → R, ∑ i, z i • monoPair W i = fun a => monoPair W k (a.1,a.1+a.2) := by
    apply (mem_span_range_iff_exists_fun R).mp
    simpa only [pairs,monoPair, pow_zero,mul_one] using in_shear W c hadd k.1.val 0 k.2.val
  choose M hM using hc
  refine ⟨Matrix.of M,?_⟩
  intro a b k
  have ht := congrFun (hM k) (a,b)
  rw [Finset.sum_apply] at ht
  exact ht

omit [Fintype A] in
theorem addition [IsDomain R] (ne : c ≠ 0)
    (h : ∀ a b : A, 1+c*W (a+b) = (1+c*W a)*(1+c*W b)) (a b : A) :
    W (a+b) = W a + W b + c*W a*W b := by
  apply mul_left_cancel₀ ne
  have he := h a b
  apply add_left_cancel (a := 1)
  rw [he]
  ring

end V88.Readings
