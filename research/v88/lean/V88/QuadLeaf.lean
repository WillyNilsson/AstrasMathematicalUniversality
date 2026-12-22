import V88.QuadRoot

/-! The exact cost of a leaf is used through a single inequality per
count pair. The tilted mass bound handles all leaves simultaneously. -/
namespace V88.GridPrice
open Finset Tile Real ReverseCut
noncomputable section

abbrev Words (L : ℕ) := Fin L → Fin 3
def tag {L : ℕ} (w : Words L) : Tag := (count w 0,count w 2)

theorem tag_size {L : ℕ} (w : Words L) : tag w ∈ box L := by
  have one (i : Fin 3) : count w i ≤ L := by
    calc
      _ ≤ ∑ _ : Fin L, 1 := Finset.sum_le_sum (fun _ _ => by split <;> simp)
      _ = L := by simp
  exact mem_box.mpr ⟨one _,one _⟩

def portion (L : ℕ) (p : Fin 3 → ℝ) (t : Tag) :=
  ∑ w : Words L, if tag w = t then mass p w else 0

theorem portion_bound (L : ℕ) (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i) (t : Tag) (z y : ℝ) :
    exp (penalty z y t) * portion L p t ≤ pressure p z y ^ L := by
  have h := ReverseCut.total (I := Fin L) p z y
  rw [Fintype.card_fin] at h
  rw [← h,portion,mul_sum]
  apply sum_le_sum
  intro w _
  by_cases e : tag w = t
  · rw [ite_eq_left e,← e]
    exact le_rfl
  · rw [ite_eq_right e,mul_zero]
    exact mul_nonneg (exp_pos _).le (mass_nn _ hp _)

theorem leaf {L : ℕ} (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i)
    {t : Tag} {w W a C z y : ℝ} (pos : 0 < W)
    (test : pressure p z y ≤ exp a)
    (price : exp ((C-L*w)/W) ≤ portion L p t) :
    C ≤ (L*w + W*L*a) + penalty (-(W*z)) (-(W*y)) t := by
  have e := (mul_le_mul_of_nonneg_left price (exp_pos (penalty z y t)).le).trans
    ((portion_bound L p hp t z y).trans
      (pow_le_pow_left₀ (pressure_nn _ hp _ _) test _))
  rw [← exp_add,← exp_nat_mul,exp_le_exp] at e
  have f := (div_le_iff₀ pos).mp (le_sub_iff_add_le'.mpr e)
  unfold penalty at f ⊢
  linarith only [f]

end
end V88.GridPrice
