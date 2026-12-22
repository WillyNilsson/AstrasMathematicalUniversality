import V88.CycleLattice

/-! Compact local laws are identifiable even when the direct-sum
width is not known or is zero at some samples. -/
namespace V88.Cycle
open Set Topology Filter

noncomputable section
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  (E : AddSubmonoid C(X, ℝ))

theorem ramp_closed (m : softMax E) {f} (hf : f ∈ (ratios E).topologicalClosure) :
    f ⊔ 0 ∈ (ratios E).topologicalClosure := by
  let G := ratios E
  let p : C(ℝ,ℝ) := ⟨fun x => max x 0,continuous_id.sup continuous_const⟩
  have act : MapsTo (fun g : C(X,ℝ) => p.comp g) (G : Set C(X,ℝ))
      (closure (G : Set C(X,ℝ))) := by
    intro g hg
    exact ramp E m hg
  have h := act.closure (ContinuousMap.continuous_postcomp p)
    (show f ∈ closure (G : Set C(X,ℝ)) from hf)
  rw [closure_closure] at h
  exact h

omit [CompactSpace X] in
theorem interpolate {c : ℝ} (hc : c ≠ 0) (one : ContinuousMap.const X c ∈ E)
    (sep : ∀ x y : X, x ≠ y → ∃ a ∈ E, a x ≠ a y) :
    ((ratios E).topologicalClosure : Set C(X, ℝ)).SeparatesPointsStrongly := by
  intro u x y
  have all (r : ℝ) : ContinuousMap.const X r ∈ (ratios E).topologicalClosure := by
    convert scaled E (member E one) (r/c) using 1
    ext z
    simp [div_mul_cancel₀ _ hc]
  by_cases eq : x = y
  · subst y
    exact ⟨_,all (u x),rfl,rfl⟩
  obtain ⟨a,ha,ne⟩ := sep x y eq
  let r := (u x-u y)/(a x-a y)
  let t := u y-r*a y
  refine ⟨_,(ratios E).topologicalClosure.add_mem
    (scaled E (member E ha) r) (all t),?_,?_⟩
  · change r * a x + t = u x
    have e : r*(a x-a y) = u x-u y := div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
    unfold t
    linarith
  change r*a y+t = u y
  unfold t
  ring

theorem dense (m : softMax E) {c : ℝ} (hc : c ≠ 0) (one : ContinuousMap.const X c ∈ E)
    (sep : ∀ x y : X, x ≠ y → ∃ a ∈ E, a x ≠ a y) :
    Dense (ratios E : Set C(X,ℝ)) := by
  let G := (ratios E).topologicalClosure
  have join (f : C(X,ℝ)) (hf : f ∈ G) (g : C(X,ℝ)) (hg : g ∈ G) :
      f ⊔ g ∈ G := by
    have eq : f ⊔ g = (f-g) ⊔ 0 + g := by
      ext x
      simp only [ContinuousMap.sup_apply,ContinuousMap.sub_apply,ContinuousMap.add_apply,
                 ContinuousMap.zero_apply]
      rcases le_total (f x) (g x) with le|le
      · rw [max_eq_right le,max_eq_right (sub_nonpos.mpr le),zero_add]
      rw [max_eq_left le,max_eq_left (sub_nonneg.mpr le),sub_add_cancel]
    rw [eq]
    exact G.add_mem (ramp_closed E m (G.sub_mem hf hg)) hg
  have meet (f : C(X,ℝ)) (hf : f ∈ G) (g : C(X,ℝ)) (hg : g ∈ G) :
      f ⊓ g ∈ G := by
    have eq : f ⊓ g = -((-f) ⊔ (-g)) := by
      ext x
      change min (f x) (g x) = -max (-(f x)) (-(g x))
      rcases le_total (f x) (g x) with le|le
      · rw [min_eq_left le,max_eq_left (neg_le_neg le),neg_neg]
      rw [min_eq_right le,max_eq_right (neg_le_neg le),neg_neg]
    rw [eq]
    exact G.neg_mem (join _ (G.neg_mem hf) _ (G.neg_mem hg))
  have top := ContinuousMap.sublattice_closure_eq_top (G : Set C(X,ℝ))
    ⟨0,G.zero_mem⟩ meet join (interpolate E hc one sep)
  change closure (closure (ratios E : Set C(X,ℝ))) = ⊤ at top
  rw [closure_closure] at top
  intro f
  rw [top]
  trivial

end
end V88.Cycle
