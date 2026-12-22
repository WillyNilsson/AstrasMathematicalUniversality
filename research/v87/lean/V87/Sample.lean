import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Shannon

/-!
One sample, arbitrarily many observations. The error depends on the
sizes of the observation ranges and is uniform in the additive reward.
-/

open Function Finset Real
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open scoped Classical

noncomputable section

namespace V87.Sampling

variable {α β : Type} (Ω : Type) [Fintype Ω]

def trials (μ : Law α) : Law (Ω → α) := Law.pi fun _ => μ

variable {Ω}

private theorem one (μ : Law α) (i : Ω) (f : α → ℝ) :
    (trials Ω μ).avg (fun z => f (z i)) = μ.avg f := by
  rw [← Law.avg_map _ (fun z : Ω → α => z i), trials, Law.pi_proj]

private theorem two (μ : Law α) {i j : Ω} (h : i ≠ j) (f : α → α → ℝ) :
    (trials Ω μ).avg (fun z => f (z i) (z j)) = μ.avg (fun x => μ.avg (f x)) := by
  let e : Fin 2 → Ω := ![i, j]
  have hi : Injective e := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [e, h, h.symm]
  let g (t : Fin 2 → α) := f (t 0) (t 1)
  change (trials Ω μ).avg (fun z => g (fun k => z (e k))) = _
  rw [← Law.avg_map _ (fun z : Ω → α => fun k => z (e k)), trials, Law.pi_reindex _ hi]
  change (μ.iid (1 + 1)).avg g = _
  rw [Law.avg_iid_succ]
  refine Law.avg_congr fun x _ => ?_
  rw [Law.avg_iid_succ]
  simp [g]

variable [Nonempty Ω]

private def ratio (μ : Law α) (i : Ω) (z : Ω → α) :=
  ((Law.uniform Ω).map z).weight (z i) * (μ.weight (z i))⁻¹

omit [Nonempty Ω] in
private theorem pair (μ : Law α) (i j : Ω) :
    (trials Ω μ).avg (fun z =>
      (if z j = z i then (1 : ℝ) else 0) * (μ.weight (z i))⁻¹) =
      1 + if j = i then (μ.supp.card : ℝ) - 1 else 0 := by
  by_cases h : j = i
  · subst j
    simp only [↓reduceIte, one_mul, add_sub_cancel]
    rw [one μ i (fun x => (μ.weight x)⁻¹), Law.avg]
    simp only [smul_eq_mul]
    rw [sum_congr rfl (g := fun _ => (1 : ℝ)) (fun _ hx => mul_inv_cancel₀ (Law.mem_supp.mp hx))]
    simp
  rw [ite_eq_right h, add_zero, two μ (Ne.symm h)
    (fun x y => (if y = x then (1 : ℝ) else 0) * (μ.weight x)⁻¹)]
  refine (Law.avg_congr (μ := μ) (g := fun _ => (1 : ℝ)) ?_).trans (Law.avg_const _ _)
  intro x hx
  rw [Law.avg_mul_const, ← Law.weight_eq, mul_inv_cancel₀ (Law.mem_supp.mp hx)]

variable (Ω)

def budget (r : ℕ) := log (1 + ((r : ℝ) - 1) / Fintype.card Ω)

variable {Ω}

private theorem ratio_avg (μ : Law α) (i : Ω) :
    (trials Ω μ).avg (ratio μ i) =
      1 + ((μ.supp.card : ℝ) - 1) / Fintype.card Ω := by
  have n : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α := Ω)
  unfold ratio
  simp only [Law.weight_eq ((Law.uniform Ω).map _), Law.avg_map, Law.avg_uniform, smul_eq_mul,
    mul_assoc, sum_mul, Law.avg_const_mul, Law.avg_sum, pair, sum_add_distrib, sum_const,
    card_univ, nsmul_eq_mul, mul_one, sum_ite_eq', mem_univ, ↓reduceIte]
  field_simp

private theorem logbound {γ : Type} (ν : Law γ) (v : γ → ℝ)
    (pos : ∀ a ∈ ν.supp, 0 < v a) :
    ν.avg (fun a => log (v a)) ≤ log (ν.avg v) := by
  obtain ⟨b, hb⟩ := ν.nonempty
  have hp := (ν.avg_pos_iff fun a h => (pos a h).le).mpr ⟨b, hb, pos b hb⟩
  have bound := ν.avg_mono (f := fun a => log (v a) - log (ν.avg v))
    (g := fun a => v a * (ν.avg v)⁻¹ - 1) (by
      intro a ha
      rw [← log_div (pos a ha).ne' hp.ne', ← div_eq_mul_inv]
      exact log_le_sub_one_of_pos (div_pos (pos a ha) hp))
  rw [Law.avg_sub, Law.avg_sub, Law.avg_const, Law.avg_mul_const, Law.avg_const,
    mul_inv_cancel₀ hp.ne', sub_self, sub_nonpos] at bound
  exact bound

private theorem slot (μ : Law α) (i : Ω) :
    μ.ent - budget Ω μ.supp.card ≤ (trials Ω μ).avg fun z =>
      -log (((Law.uniform Ω).map z).weight (z i)) := by
  have pos (z : Ω → α) (h : z ∈ (trials Ω μ).supp) : 0 < ratio μ i z := by
    exact mul_pos ((Law.uniform Ω).map_pos z (by simp))
      (inv_pos.mpr (Law.mem_supp_pos.mp (Law.mem_supp_pi.mp h i)))
  have hb := logbound _ _ pos
  rw [ratio_avg] at hb
  have h := Law.avg_congr (μ := trials Ω μ)
    (f := fun z => -log (μ.weight (z i)) - log (ratio μ i z))
    (g := fun z => -log (((Law.uniform Ω).map z).weight (z i))) (by
      intro z hz
      have u := (Law.uniform Ω).map_pos z (s := i) (by simp)
      have v := Law.mem_supp.mp (Law.mem_supp_pi.mp hz i)
      rw [ratio, log_mul u.ne' (inv_ne_zero v), log_inv]
      ring)
  rw [Law.avg_sub, one μ i (fun x => -log (μ.weight x))] at h
  rw [← h]
  exact sub_le_sub_left hb _

variable (Ω)

theorem estimate (μ : Law α) (f : α → β) :
    μ.H f - budget Ω (μ.map f).supp.card ≤
      (trials Ω μ).avg (fun z => (Law.uniform Ω).H (f ∘ z)) := by
  have raw : (μ.map f).ent - budget Ω (μ.map f).supp.card ≤
      (trials Ω (μ.map f)).avg (fun z => (Law.uniform Ω).H z) := by
    simp only [Law.H_eq_avg]
    rw [Law.avg_comm]
    exact (Law.avg_const (Law.uniform Ω) _).symm.le.trans
      ((Law.uniform Ω).avg_mono fun i _ => slot (μ.map f) i)
  unfold trials at raw
  rw [← Law.pi_map (fun _ : Ω => μ) (fun _ => f), Law.avg_map] at raw
  exact raw


private theorem reward (μ : Law α) (c : α → ℝ) :
    (trials Ω μ).avg (fun z => ((Law.uniform Ω).map z).avg c) = μ.avg c := by
  simp only [Law.avg_map]
  rw [Law.avg_comm]
  exact (Law.avg_congr fun i _ => one μ i c).trans (Law.avg_const _ _)

private theorem attained {γ : Type} (ν : Law γ) (v : γ → ℝ) :
    ∃ z ∈ ν.supp, ν.avg v ≤ v z := by
  obtain ⟨z, hz, best⟩ := ν.supp.exists_max_image v ν.nonempty
  exact ⟨z, hz, ν.avg_le best⟩

variable {ι : Type} [Fintype ι] {B : ι → Type} (F : ∀ j, α → B j)
  (d : ι → ℝ) (c : α → ℝ)

def value (μ : Law α) := (∑ j, d j * μ.H (F j)) + μ.avg c

def penalty (μ : Law α) := ∑ j, d j * budget Ω (μ.map (F j)).supp.card

/-- A single uniform experiment suffices for all marginals together.
No restriction on signs or size of the additive reward. -/
theorem round (μ : Law α) (hd : ∀ j, 0 ≤ d j) :
    ∃ z : Ω → α, (∀ i, z i ∈ μ.supp) ∧
      value F d c μ - penalty Ω F d μ ≤ value F d c ((Law.uniform Ω).map z) := by
  obtain ⟨z, hz, best⟩ := attained (trials Ω μ)
    (fun z => value F d c ((Law.uniform Ω).map z))
  refine ⟨z, Law.mem_supp_pi.mp hz, le_trans ?_ best⟩
  simp only [value, penalty, Law.avg_add, reward, Law.avg_sum, Law.avg_const_mul,
    Law.H_map, add_sub_right_comm, ← sum_sub_distrib, add_le_add_iff_right]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (estimate Ω μ (F j)) (hd j)

theorem bounded (μ : Law α) (hd : ∀ j, 0 ≤ d j) (r : ι → ℕ)
    (hr : ∀ j, (μ.map (F j)).supp.card ≤ r j) :
    ∃ z : Ω → α, (∀ i, z i ∈ μ.supp) ∧
      value F d c μ - (∑ j, d j * budget Ω (r j)) ≤ value F d c ((Law.uniform Ω).map z) := by
  obtain ⟨z, hz, best⟩ := round Ω F d c μ hd
  refine ⟨z, hz, (sub_le_sub_left ?_ _).trans best⟩
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hd j)
  have he := (μ.map (F j)).nonempty
  have hp := card_pos.mpr he
  have one_le : (1 : ℝ) ≤ (μ.map (F j)).supp.card := by exact_mod_cast hp
  exact Real.log_le_log (by positivity)
    (add_le_add_right (div_le_div_of_nonneg_right
      (sub_le_sub (by exact_mod_cast hr j) le_rfl) (by positivity)) _)

end V87.Sampling
