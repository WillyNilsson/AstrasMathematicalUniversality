import V88.PairCover

/-! One pair-sum factor, with arbitrary correlations in the rest of the
array. Partition its alphabet and charge the first part to the first
site, the complementary part to the two vertical sites. -/
namespace V88.Pairing
open Matrix Finset
noncomputable section

variable {H V X S W Y Z K k : Type} [Fintype H] [Fintype V] [Fintype X] [Fintype S]
  [Fintype W] [Fintype Y] [Fintype Z] [Field K]

omit [Fintype H] [Fintype V] in
theorem narrow_part (A : S → Matrix H W K)
    (C : S → Matrix V Y K) (D : S → Matrix Z V K)
    (L : W → Matrix Y V K) (M : W → Matrix V Z K) (i : H) :
    (∑ s, ∑ w, A s i w • (C s * L w + M w * D s)) =
      (Matrix.of fun b (p : S × Y) => C p.1 b p.2) *
        (Matrix.of fun (p : S × Y) b => (∑ w, A p.1 i w • L w) p.2 b) +
      (Matrix.of fun b (p : S × Z) => (∑ w, A p.1 i w • M w) b p.2) *
        (Matrix.of fun (p : S × Z) b => D p.1 p.2 b) := by
  calc
    _ = ∑ s, (C s * (∑ w, A s i w • L w) + (∑ w, A s i w • M w) * D s) := by
      simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
        smul_add,Finset.sum_add_distrib]
    _ = _ := by
      ext b d
      simp only [Matrix.sum_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.of_apply,
        Fintype.sum_prod_type,Finset.sum_add_distrib]

variable [DecidableEq H] [DecidableEq V] [CommRing k] [Nontrivial k]

theorem tradeoff (R : ValuationSubring K) (ρ : R →+* k)
    (U : H → H → Matrix V V R)
    (red : ∀ i j, ρ.mapMatrix (U i j) = if i = j then 1 else 0)
    (A : X ⊕ S → Matrix H W K)
    (C : X ⊕ S → Matrix V Y K) (D : X ⊕ S → Matrix Z V K)
    (L : H → W → Matrix Y V K) (M : H → W → Matrix V Z K)
    (he : ∀ i j, R.subtype.mapMatrix (U i j) =
      ∑ x, ∑ w, A x i w • (C x * L j w + M j w * D x)) :
    Fintype.card H ≤ Fintype.card X * Fintype.card W ∨
      Fintype.card V ≤ Fintype.card S * (Fintype.card Y + Fintype.card Z) := by
  let P : Matrix H (X × W) K := Matrix.of fun i p => A (.inl p.1) i p.2
  let J := fun (p : X × W) j => C (.inl p.1) * L j p.2 + M j p.2 * D (.inl p.1)
  let C' : Matrix V (S × Y) K := Matrix.of fun b p => C (.inr p.1) b p.2
  let D' : Matrix (S × Z) V K := Matrix.of fun p b => D (.inr p.1) p.2 b
  let L' := fun i j => Matrix.of fun (p : S × Y) b =>
    (∑ w, A (.inr p.1) i w • L j w) p.2 b
  let M' := fun i j => Matrix.of fun b (p : S × Z) =>
    (∑ w, A (.inr p.1) i w • M j w) b p.2
  have hp (i j : H) : R.subtype.mapMatrix (U i j) =
      (∑ t, P i t • J t j) + C' * L' i j + M' i j * D' := by
    rw [he,Fintype.sum_sum_type,add_assoc,Fintype.sum_prod_type]
    exact congrArg (_ + ·) (narrow_part (fun s => A (.inr s))
      (fun s => C (.inr s)) (fun s => D (.inr s)) (L j) (M j) i)
  simpa only [Fintype.card_prod,Nat.mul_add] using cover R ρ U red P J C' D' L' M' hp

end
end V88.Pairing
