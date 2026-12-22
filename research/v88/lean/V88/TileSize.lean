import V88.TileDeep

/-! Hit every sufficiently large log alphabet. The cell repetition
factor stays in a fixed interval while the side length doubles. -/
namespace V88.Tile
noncomputable section

theorem cover (B : ℕ) {u t : ℝ} (hb : 0 < B) (hu : 0 < u) (ht : B*u ≤ t) :
    ∃ k L : ℕ, B ≤ L ∧ L ≤ 2*B ∧ t < 2*(2:ℝ)^k*B*u ∧
      t ≤ (2:ℝ)^k*L*u ∧ (2:ℝ)^k*L*u ≤ (1+1/(B:ℝ))*t := by
  have hp : (0:ℝ) < B := by exact_mod_cast hb
  have v := mul_pos hp hu
  have p := v.trans_le ht
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((one_le_div v).mpr ht) (by norm_num : (1:ℝ)<2)
  have f := (le_div_iff₀ v).mp hk
  have e := (div_lt_iff₀ v).mp hk'
  rw [pow_succ] at e
  let m := (2:ℝ)^k
  have pm : 0 < m*u := by unfold m; positivity
  let L := ⌈t/(m*u)⌉₊
  have a : (B:ℝ) ≤ t/(m*u) := (le_div_iff₀ pm).mpr (by unfold m; linarith only [f])
  have b : t/(m*u) < 2*B := (div_lt_iff₀ pm).mpr (by unfold m; linarith only [e])
  have c := Nat.le_ceil (t/(m*u))
  have d : (L:ℝ) < t/(m*u)+1 := Nat.ceil_lt_add_one (div_nonneg p.le pm.le)
  refine ⟨k,L,Nat.cast_le (α := ℝ) |>.mp (a.trans c),Nat.ceil_le.mpr ?_,
    by linarith only [e],?_,?_⟩
  · simpa using b.le
  · have j := (div_le_iff₀ pm).mp c
    change t ≤ (L:ℝ)*(m*u) at j
    change t ≤ m*L*u
    linarith only [j]
  · have j := (lt_div_iff₀ pm).mp (sub_lt_iff_lt_add.mpr d)
    have w : m*u ≤ t/B := (le_div_iff₀ hp).mpr (by unfold m;linarith only [f])
    change m*L*u ≤ _
    simp only [div_eq_mul_inv] at w ⊢
    linarith only [j,w]

theorem quadratic {B k : ℕ} {u t θ : ℝ} (hb : 0 < B) (hu : 0 < u)
    (ht : 0 < t) (hθ : 0 < θ) (h : t < 2*(2:ℝ)^k*B*u) :
    θ/(2*B*u)^2*t^2 < θ*((2:ℝ)^k)^2 := by
  have hp : (0:ℝ) < B := by exact_mod_cast hb
  have a : t/(2*B*u) < (2:ℝ)^k := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have b := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ a (by positivity) (by decide : 2 ≠ 0)) hθ
  rw [div_pow] at b
  simp only [div_eq_mul_inv] at b ⊢
  linarith only [b]

end
end V88.Tile
