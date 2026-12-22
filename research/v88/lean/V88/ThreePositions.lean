import V88.DiskFamily

/-! The three projective positions can be checked over an arbitrary
field of characteristic zero, including each completion. -/
namespace V88.View
open Finset
noncomputable section

section
variable {K : Type*} [Field K] [DecidableEq K]

def chart (c : K) : Option K → Option K
  | none => none
  | some z => if z = c then none else some ((z-c)+(z-c)⁻¹)

theorem coincidence {c z t : K} (ne : z ≠ t)
    (h : chart c (some z) = chart c (some t)) : (z-c)*(t-c)=1 := by
  by_cases hz : z = c
  · have nt : t ≠ c := ne.symm.trans_eq hz
    simp [chart,hz,nt] at h
  by_cases ht : t = c
  · simp [chart,hz,ht] at h
  have nz := sub_ne_zero.mpr hz
  have nt := sub_ne_zero.mpr ht
  simp [chart,hz,ht] at h
  have pol : (z-t)*((z-c)*(t-c)-1)=0 := by
    field_simp at h
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp pol).resolve_left (sub_ne_zero.mpr ne))

omit [DecidableEq K] in
theorem two_centers {c d z t : K} (cd : c ≠ d)
    (h : (z-c)*(t-c)=1) (g : (z-d)*(t-d)=1) : z+t=c+d := by
  have pol : (d-c)*(z+t-(c+d))=0 := by linear_combination h-g
  exact sub_eq_zero.mp ((mul_eq_zero.mp pol).resolve_left (sub_ne_zero.mpr cd.symm))

theorem three {c d e : K} (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (z t : Option K)
    (h : chart c z = chart c t)
    (g : chart d z = chart d t)
    (k : chart e z = chart e t) : z = t := by
  have pole (x : K) (y : K) (p : chart x none = chart x (some y)) : y = x := by
    by_contra n
    simp [chart,n] at p
  cases z with
  | none =>
    cases t with
    | none => rfl
    | some y => exact (cd ((pole c y h).symm.trans (pole d y g))).elim
  | some x =>
    cases t with
    | none => exact (cd ((pole c x h.symm).symm.trans (pole d x g.symm))).elim
    | some y =>
      apply congrArg some
      by_contra ne
      have u := two_centers cd (coincidence ne h) (coincidence ne g)
      have v := two_centers ce (coincidence ne h) (coincidence ne k)
      exact de (add_left_cancel (u.symm.trans v))

end

def triple : Family where
  centers := {0,3,6}
  many := by
    simp [card_insert_of_notMem]
  gap := by
    intro i hi j hj n
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | contradiction | norm_num [Complex.norm_ofNat]

theorem triple_bound (t u : Mass (ℂ × Point)) :
    dist (triple.algorithm.recover t) (triple.algorithm.recover u) ≤ 2*dist t u := by
  have h := triple.robust t u
  have eq : triple.centers.card = 3 := by
    simp [triple,card_insert_of_notMem]
  rw [eq] at h
  norm_num at h
  exact h

end
end V88.View
