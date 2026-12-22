import V88.Congruence
import Mathlib.LinearAlgebra.Multilinear.Curry

/-! A sharp obstruction for two consecutive slopes. The lower bound needs only
the two multiplicities, even if the slopes are far apart. -/

open Finset

namespace V88.Slope

abbrev Point := ℤ × ℤ
abbrev Form (ι : Type) := MultilinearMap (RingHom.id ℤ) (fun _ : ι => Point) ℤ

def unit : Point := (0,1)
def side : Point := (1,0)
def cheap (m : ℤ) : Point := (m,1)
def scale (m n : ℕ) (tag : Bool) : ℤ := if tag then m else n

variable {ι : Type} [Fintype ι]

def count (tag : ι → Bool) (b : Bool) : ℕ :=
  ∑ i, if tag i = b then 1 else 0

def changed (c v : ι → Point) : ℕ :=
  ∑ i, if v i = c i then 0 else 1

/-- All vectors on fewer than p slots are free, the rest are the specified generators. -/
def Kills (f : Form ι) (c : ι → Point) (p : ℕ) : Prop :=
  ∀ v, changed c v < p → f v = 0

def Bounded (f : Form ι) (L : ℕ) : Prop :=
  ∀ v : ι → Point, (∀ i, v i = unit ∨ v i = side) → (f v).natAbs ≤ L

theorem count_filter (tag : ι → Bool) (b : Bool) :
    count tag b = #{i | tag i = b} := by simp [count]

theorem count_total (tag : ι → Bool) :
    count tag true + count tag false = Fintype.card ι := by
  unfold count
  rw [← sum_add_distrib]
  simpa using sum_const_nat (s := (univ : Finset ι)) (m := 1)
    (f := fun i => (if tag i = true then 1 else 0) + (if tag i = false then 1 else 0))
    (by intro i _; cases tag i <;> simp)

theorem product (s : Finset ι) (tag : ι → Bool) (p m n : ℕ) (h : p ≤ #s) :
    ((m ^ (p - count tag false) * n ^ (p - count tag true) : ℕ) : ℤ) ∣
      ∏ i ∈ s, scale m n (tag i) := by
  have t := card_filter_add_card_filter_not (s := s) (fun i => tag i = true)
  have first : #{i ∈ s | tag i = true} ≤ count tag true := by
    rw [count_filter]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  have second : #{i ∈ s | ¬tag i = true} ≤ count tag false := by
    rw [count_filter]
    simp only [Bool.not_eq_true]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  simp only [scale, prod_ite, prod_const, Int.natCast_mul, Int.natCast_pow]
  exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))

/-- Divisibility is valid for any choice of slopes and any common divisor
of all the products on the surviving sets. -/
theorem divisible (f : Form ι) (d : ι → ℤ) (p : ℕ)
    (vanish : Kills f (fun i => cheap (d i)) p)
    {D : ℤ} (common : ∀ s : Finset ι, p ≤ #s → D ∣ ∏ i ∈ s, d i) :
    D ∣ f (fun _ => unit) := by
  classical
  let c := fun i => cheap (d i)
  let u := fun i => d i • (-side)
  have split : (fun _ : ι => unit) = u + c := by
    funext i
    ext <;> simp [u, c, unit, cheap, side]
  rw [split, f.map_add_univ]
  refine dvd_sum fun s _ => ?_
  by_cases hs : p ≤ #s
  · have eq : s.piecewise u c =
        fun i => (if i ∈ s then d i else 1) • (s.piecewise (fun _ => -side) c i) := by
      funext i
      by_cases hi : i ∈ s <;> simp [hi, u]
    rw [eq, f.map_smul_univ]
    simp only [RingHom.id_apply, smul_eq_mul, prod_ite_mem_eq]
    exact dvd_mul_of_dvd_left (common s hs) _
  · have bd : changed c (s.piecewise u c) ≤ #s := by
      unfold changed
      calc _ ≤ ∑ i, if i ∈ s then (1 : ℕ) else 0 := by
                    refine sum_le_sum fun i _ => ?_
                    by_cases hi : i ∈ s
                    · simp only [hi, ite_true]
                      split <;> simp
                    · simp [hi]
           _ = _ := by simp
    rw [vanish _ (lt_of_le_of_lt bd (Nat.lt_of_not_ge hs))]
    exact dvd_zero _

def minimum (m n a b p : ℕ) := m ^ (p - b) * n ^ (p - a)

/-- This lower bound does not require the slopes to be consecutive. -/
theorem lower (f : Form ι) (tag : ι → Bool) (p m n L : ℕ)
    (kills : Kills f (fun i => cheap (scale m n (tag i))) p)
    (ne : f (fun _ => unit) ≠ 0) (bound : Bounded f L) :
    minimum m n (count tag true) (count tag false) p ≤ L := by
  have h := divisible f (fun i => scale m n (tag i)) p kills
    (fun s hs => product s tag p m n hs)
  exact (by simpa only [minimum, Int.natAbs_natCast] using Int.natAbs_le_of_dvd_ne_zero h ne :
    minimum m n (count tag true) (count tag false) p ≤ (f (fun _ => unit)).natAbs).trans
      (bound _ fun _ => Or.inl rfl)

end V88.Slope
