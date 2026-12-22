import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-! A rank-one first flattening of a symmetric table gives a pure
divided power. No division by a factorial is involved. -/
namespace V88.WordTable

variable {K I : Type} [Field K] (f : List I → K) (m : ℕ)

def cyclic : Prop :=
  ∀ i (w : List I), w.length = m → f (i::w) = f (w++[i])

def minors : Prop :=
  ∀ i j (x y : List I), x.length = m → y.length = m →
    f (i::x) * f (j::y) = f (j::x) * f (i::y)

def pure : Prop :=
  ∃ (a : K) (d : I → K), ∀ w : List I, w.length = m+1 → f w = a * (w.map d).prod

theorem swap (rot : cyclic f m) (hm : minors f m) (z : List I) (hz : z.length = m)
    (x y t : List I) (h : x.length = y.length) (ht : x.length + t.length = m+1) :
    f (x++t) * (y.map (fun i => f (i::z))).prod =
      f (y++t) * (x.map (fun i => f (i::z))).prod := by
  induction x generalizing y t with
  | nil =>
    cases y with
    | nil => rfl
    | cons => simp at h
  | cons i x ih =>
    cases y with
    | nil => simp at h
    | cons j y =>
      simp only [List.length_cons] at h ht
      have hx : (x++t).length = m := by rw [List.length_append]; omega
      have hy : (y++t).length = m := by rw [List.length_append]; omega
      have e := ih y (t++[j]) (by omega) (by simp; omega)
      rw [← List.append_assoc, ← List.append_assoc,← rot j _ hx,← rot j _ hy] at e
      simp only [List.cons_append,List.map_cons,List.prod_cons]
      rw [← mul_assoc,hm i j _ _ hx hz,mul_assoc,mul_comm (f (i::z)),
          ← mul_assoc,e,mul_assoc,mul_comm _ (f (i::z))]

theorem iff_pure (rot : cyclic f m) (i : I) (z : List I)
    (hz : z.length = m) (ne : f (i::z) ≠ 0) : minors f m ↔ pure f m := by
  constructor
  · intro hm
    let d (j : I) := f (j::z)
    let y := List.replicate (m+1) i
    refine ⟨f y / f (i::z)^(m+1),d,?_⟩
    intro w hw
    have e := swap f m rot hm z hz w y [] (by simp [y,hw]) (by simp [hw])
    simp only [List.append_nil] at e
    have hy : (y.map (fun j => f (j::z))).prod = f (i::z)^(m+1) := by
      simp [y,List.prod_replicate]
    rw [hy] at e
    rw [div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ ne)]
    exact e
  rintro ⟨a,d,he⟩ i j x y hx hy
  rw [he _ (by simp [hx]),he _ (by simp [hy]),he _ (by simp [hx]),he _ (by simp [hy])]
  simp only [List.map_cons,List.prod_cons]
  ring

end V88.WordTable
