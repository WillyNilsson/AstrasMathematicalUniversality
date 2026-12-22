import V88.TileLoss
import V88.TileMass

/-! Quadratic precision in the number of strands, under explicit
geometric upper bounds on single tiles, joins, sums and the boundary. -/
namespace V88.Tile
noncomputable section

variable {Q A : Type} [Fintype Q] [CommRing A]

theorem deepen (k : ℕ) {u r g w δ θ x : ℝ} (hu : 0 < u) (hr : 0 ≤ r)
    (hd : 0 ≤ δ) (hd' : δ ≤ 4) (hg : (2:ℝ)^k*r = g) (ht : g < 1)
    (hp : 0 ≤ θ) (hq : θ ≤ 1) (feePaid : x*u+52*w ≤ (1-θ)*δ*u)
    (opt : Shift.gap 1 x = g*x-2*g^2/(3*(1-g)))
    (P : Value (Ends Q Q) A (r*w))
    (U E : Ends Q Q → A) {J : Ideal A} (errors : ∀ i, E i ∈ J)
    (full : U+E = wires A)
    (huv : P.cost 0 U ≤ (4-δ)*r*u) (hev : P.cost 0 E ≤ 4*r*u)
    (H : (Ends (Block Q k) (Block Q k) → A) → ℝ)
    (boundary : ∀ V, H ((square Q k).read V) ≤
      P.cost (2*k) V + edges (2^k) u r) :
    ∃ n : ℕ, θ*((2:ℝ)^k)^2 < n ∧
      ∃ Z : Ends (Block Q k) (Block Q k) → A,
        (∀ o, wires A o - Z o ∈ J^n) ∧ H Z ≤ (4-Shift.gap 1 x)*2^k*u ∧
        ∀ α : AbsoluteValue A ℝ, ∀ M : ℝ, (∀ i, α (U i)+α (E i) ≤ M) →
          ∀ o, α (Z o) ≤ (Fintype.card Q:ℝ)^(internal k)*M^((2^k)^2) := by
  let m := (2:ℕ)^k
  have em : (m:ℝ) = 2^k := by simp [m]
  have ee : 2^(2*k) = m^2 := by rw [mul_comm,pow_mul]
  obtain ⟨j,hj,bj,pj⟩ := round (m := m) hp hq
  have pa : 0 ≤ (4-δ)*r*u := by
    have := sub_nonneg.mpr hd'
    positivity
  have pb : 0 ≤ δ*r*u := by positivity
  let V := cut U E (2*k) j
  have bv := upper P U E pa pb huv (by linarith only [hev]) k j (by rwa [ee])
  refine ⟨j+1,?_,(square Q k).read V,fun o => ?_,?_,
    fun α _ hy o => boundary_house α U E hy k j o⟩
  · rw [Nat.cast_add,Nat.cast_one,← em]
    exact pj
  · have co := (square Q k).congr _ _ (precision U E errors (2*k) j) o
    rwa [full,connect] at co
  have eq : (2:ℝ)^(2*k) = (m:ℝ)^2 := by exact_mod_cast ee
  rw [eq] at bv
  rw [opt,← em]
  exact (boundary V).trans ((add_le_add_left bv _).trans
    (outer hu hr hd (by rw [em,hg]) ht bj feePaid))

end
end V88.Tile
