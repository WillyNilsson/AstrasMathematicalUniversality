import V88.TileEdge

/-! A strict tile loss, reduced by the tolerated error fraction and
per-cell charge, gives a positive loss per outer strand. -/
namespace V88.Tile
noncomputable section

theorem outer {m j : ℕ} {u r g w δ θ x : ℝ} (hu : 0 < u) (hr : 0 ≤ r)
    (hd : 0 ≤ δ) (hg : m*r = g) (ht : g < 1)
    (hj : (j:ℝ) ≤ θ * (m:ℝ)^2)
    (feePaid : x*u+52*w ≤ (1-θ)*δ*u) :
    ((4-δ)*r*u+52*(r*w))*(m:ℝ)^2 + j*(δ*r*u) + edges m u r ≤
      (4-(g*x-2*g^2/(3*(1-g))))*m*u := by
  have a := mul_le_mul_of_nonneg_right hj
    (show 0 ≤ δ*r*u by positivity)
  have f := mul_le_mul_of_nonneg_right feePaid (show 0 ≤ r*(m:ℝ)^2 by positivity)
  have b : ((4-δ)*r*u+52*(r*w))*(m:ℝ)^2 + j*(δ*r*u) ≤
      m*u*(4*g-g*x) := by
    rw [← hg]
    linarith only [a,f]
  exact le_trans (add_le_add b (edge_simple m hu.le ht hg)) (le_of_eq (by ring))

theorem choose {x : ℝ} (p : 0 < x) :
    ∃ g : ℝ, 0 < g ∧ g < 1 ∧ Shift.gap 1 x = g*x-2*g^2/(3*(1-g)) := by
  obtain ⟨g,hg,ht,eq⟩ := Shift.realize (s := 1) (r := 1) one_pos p one_pos
  simp only [div_one,mul_one] at eq
  refine ⟨g,lt_of_le_of_ne hg ?_,ht,eq⟩
  rintro rfl
  have z := Shift.gap_pos one_pos p
  simp at eq
  exact z.ne' eq

theorem round {m : ℕ} {θ : ℝ} (p : 0 ≤ θ) (q : θ ≤ 1) :
    ∃ j : ℕ, j ≤ m^2 ∧ (j:ℝ) ≤ θ * (m:ℝ)^2 ∧ θ*(m:ℝ)^2 < j+1 := by
  refine ⟨⌊θ*(m:ℝ)^2⌋₊,?_,Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩
  have h := (Nat.floor_le (show 0 ≤ θ*(m:ℝ)^2 by positivity)).trans
    (mul_le_of_le_one_left (by positivity) q)
  exact_mod_cast h

end
end V88.Tile
