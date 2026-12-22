import V88.WireSlope

/-! A positive floor E on short tests forbids a sublinear deficit
on long tests, including when a new distance is used at every size. -/
namespace V88.Shift
noncomputable section

def gap (s x : ℝ) := (2*s/3)*(Real.sqrt (1 + 3*x/(2*s))-1)^2

theorem gap_pos {s x : ℝ} (hs : 0 < s) (hx : 0 < x) : 0 < gap s x := by
  have i : 1 < Real.sqrt (1+3*x/(2*s)) := by
    have := Real.sq_sqrt (show 0 ≤ 1+3*x/(2*s) by positivity)
    have h := Real.sqrt_nonneg (1+3*x/(2*s))
    nlinarith only [this,h,show 0 < 3*x/(2*s) by positivity]
  unfold gap
  have := sub_pos.mpr i
  positivity

theorem realize {s E r : ℝ} (hs : 0 < s) (he : 0 < E) (hr : 0 < r) :
    ∃ g : ℝ, 0 ≤ g ∧ g < 1 ∧ gap s (E/r) = g*E/r - 2*s*g^2/(3*(1-g)) := by
  let u := Real.sqrt (1+3*(E/r)/(2*s))
  have p : 0 < u := by unfold u; positivity
  have t : u^2 = 1+3*(E/r)/(2*s) := Real.sq_sqrt (by positivity)
  have a : 1 ≤ u := by
    nlinarith only [p,t,show 0 < 3*(E/r)/(2*s) by positivity]
  have e : E = 2*s*r*(u^2-1)/3 := by rw [t]; field_simp; ring
  refine ⟨(u-1)/u,div_nonneg (sub_nonneg.mpr a) p.le,
    (div_lt_one p).mpr (by linarith),?_⟩
  change (2*s/3)*(u-1)^2 = _
  rw [show 1-(u-1)/u = 1/u by field_simp;ring,e]
  field_simp
  ring

variable {d : Cost} {s : ℝ}

theorem Cap.gap (h : Cap d s) {r R E : ℝ} (hs : 0 < s)
    (hr : 0 < r) (hR : 0 < R) (he : 0 < E) (hl : ∀ a, E ≤ loss d s r a) :
    Shift.gap s (E/r)*R - E ≤ loss d s R (0,0) := by
  obtain ⟨g,hg,ht,eq⟩ := realize hs he hr
  rw [eq]
  exact h.slope hr hR he.le hg ht hl

theorem translate {r R E : ℝ} (h : Cap d s) (hs : 0 < s)
    (hr : 0 < r) (hR : 0 < R) (he : 0 < E)
    (x : loss d s R (0,0)+E < gap s (E/r)*R) :
    ∃ a : Point, loss d s r a < E := by
  by_contra! hbad
  linarith only [x,h.gap hs hr hR he hbad]

end
end V88.Shift
