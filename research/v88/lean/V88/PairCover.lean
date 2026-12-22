import V88.PairLift

/-! A three-site slice cover obstructs every integral model of a
crossing. The fourth site is free throughout. -/
namespace V88.Pairing
open Matrix Finset
noncomputable section

variable {H V X Y Z K k : Type} [Fintype H] [Fintype V] [Fintype X] [Fintype Y]
  [Fintype Z] [Field K]

theorem narrow (P : Matrix H X K) (h : Fintype.card X < Fintype.card H) :
    ∃ x : H → K, x ≠ 0 ∧ vecMul x P = 0 := by
  have hn : ¬ Function.Injective (fun x => vecMul x P) := by
    intro ht
    have hr := (Matrix.vecMul_injective_iff.mp ht).rank_matrix
    exact h.not_ge (hr ▸ P.rank_le_card_width)
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨x,y,hxy,ne⟩ := hn
  refine ⟨x-y,sub_ne_zero.mpr ne,?_⟩
  rw [sub_vecMul,hxy,sub_self]

theorem two_blocks (C : Matrix V Y K) (D : Matrix Z V K)
    (L : Matrix Y V K) (M : Matrix V Z K) :
    (C * L + M * D).rank ≤ Fintype.card Y + Fintype.card Z := by
  let A : Matrix V (Y ⊕ Z) K := Matrix.of fun i => Sum.elim (C i) (M i)
  let B : Matrix (Y ⊕ Z) V K := Matrix.of (Sum.elim L D)
  have he : C * L + M * D = A * B := by
    ext i j
    rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_sum_type]
    rfl
  rw [he,← Fintype.card_sum]
  exact (rank_mul_le_left A B).trans (rank_le_card_width A)

theorem contract (P : Matrix H X K) (J : X → Matrix V V K)
    (C : Matrix V Y K) (D : Matrix Z V K)
    (L : H → Matrix Y V K) (M : H → Matrix V Z K)
    (x : H → K) (hx : vecMul x P = 0) :
    (∑ i, x i • ((∑ t, P i t • J t) + C * L i + M i * D)).rank ≤
      Fintype.card Y + Fintype.card Z := by
  have vanish : (∑ i, x i • (∑ t, P i t • J t)) = 0 := by
    simp only [Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro t _
    rw [← Finset.sum_smul]
    change vecMul x P t • J t = 0
    rw [hx,Pi.zero_apply,zero_smul]
  simp only [smul_add,Finset.sum_add_distrib,vanish,zero_add]
  have h := two_blocks C D (∑ i, x i • L i) (∑ i, x i • M i)
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul] at h
  exact h

variable [DecidableEq H] [DecidableEq V] [CommRing k] [Nontrivial k]

/-- Cover a tensor by X slices on the first wire and by Y and Z
slices at the two ends of the second wire. -/
theorem cover (R : ValuationSubring K) (ρ : R →+* k)
    (U : H → H → Matrix V V R)
    (red : ∀ i j, ρ.mapMatrix (U i j) = if i = j then 1 else 0)
    (P : Matrix H X K) (J : X → H → Matrix V V K)
    (C : Matrix V Y K) (D : Matrix Z V K)
    (L : H → H → Matrix Y V K) (M : H → H → Matrix V Z K)
    (he : ∀ i j, R.subtype.mapMatrix (U i j) =
      (∑ t, P i t • J t j) + C * L i j + M i j * D) :
    Fintype.card H ≤ Fintype.card X ∨
      Fintype.card V ≤ Fintype.card Y + Fintype.card Z := by
  by_cases ht : Fintype.card H ≤ Fintype.card X
  · exact Or.inl ht
  obtain ⟨x,hx,h0⟩ := narrow P (lt_of_not_ge ht)
  obtain ⟨c,j,hj⟩ := through R ρ U red x hx
  right
  rw [← hj]
  simp only [he]
  exact contract P (fun t => J t j) C D (fun i => L i j) (fun i => M i j)
    (c • x) (by rw [smul_vecMul,h0,smul_zero])

end
end V88.Pairing
