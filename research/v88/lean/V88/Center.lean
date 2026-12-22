import New.Model.Gaussian.ProductFormula.LocalFunctional

/-! Classify the restricted absolute value of a valued point, including
the trivial direction separately. No valuation on an auxiliary algebra
is assumed to have zero kernel. -/

open NumberField IsDedekindDomain Real Tensor
open scoped NNReal Classical

noncomputable section

namespace V88.Places

variable {K : Type} [Field K] [NumberField K]
abbrev Prime (K : Type) [Field K] := HeightOneSpectrum (𝓞 K)

variable (v : ValuedPoint (𝓞 K))

private def center : Ideal (𝓞 K) where
  carrier := {a | v.val a < 1}
  add_mem' {x y} hx hy := (v.val.map_add x y).trans_lt (max_lt hx hy)
  zero_mem' := by change v.val 0 < 1; simp
  smul_mem' a x hx := by
    change v.val (a * x) < 1
    rw [map_mul]
    exact (mul_le_of_le_one_left' (v.le_one a)).trans_lt hx

omit [NumberField K] in
private theorem centerPrime : (center v).IsPrime := by
  constructor
  · rw [Ideal.ne_top_iff_one]
    change ¬ v.val 1 < 1
    simp
  · intro x y
    change v.val (x * y) < 1 → v.val x < 1 ∨ v.val y < 1
    rw [map_mul]
    contrapose!
    exact fun h => one_le_mul_of_one_le_of_one_le h.1 h.2

private theorem equalValue (p : Prime K) (hp : ∀ a, a ∈ p.asIdeal ↔ v.val a < 1)
    {x y : 𝓞 K} (hy : y ≠ 0) (h : p.intValuation x = p.intValuation y) :
    v.val x = v.val y := by
  let f := algebraMap (𝓞 K) K
  have ny : f y ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective _ _)).mpr hy
  have hv : p.valuation K (f x / f y) = 1 := by
    rw [map_div₀, p.valuation_of_algebraMap, p.valuation_of_algebraMap, h,
      div_self (p.intValuation_ne_zero y hy)]
  obtain ⟨a,b,e⟩ := p.exists_primeCompl_mul_eq_of_integer _ hv.le
  change f x / f y * f b = f a at e
  have ha : p.intValuation a = 1 := by
    have d := congrArg (p.valuation K) e
    rw [map_mul, hv, one_mul, p.valuation_of_algebraMap, p.valuation_of_algebraMap] at d
    exact d.symm.trans (HeightOneSpectrum.intValuation_eq_one_iff.mpr b.property)
  have one (z : 𝓞 K) (hz : z ∉ p.asIdeal) : v.val z = 1 :=
    (v.le_one z).antisymm (not_lt.mp (fun h => hz ((hp _).mpr h)))
  have eq : x * (b : 𝓞 K) = a * y := by
    apply IsFractionRing.injective (𝓞 K) K
    rw [map_mul, map_mul]
    rw [div_mul_eq_mul_div] at e
    exact (div_eq_iff ny).mp e
  have hh := congrArg v.val eq
  rwa [map_mul, map_mul, one _ b.property, one _ (HeightOneSpectrum.intValuation_eq_one_iff.mp ha),
    mul_one, one_mul] at hh

def AtRate (p : Prime K) (t : ℝ) : Prop :=
  ∀ a : 𝓞 K, a ≠ 0 → (v.val a : ℝ) = exp (-(t * (p.ord (a : K) : ℝ)))

def Trivial : Prop := ∀ a : 𝓞 K, a ≠ 0 → v.val a = 1

theorem classify (faithful : ∀ a : 𝓞 K, a ≠ 0 → v.val a ≠ 0) :
    Trivial v ∨ ∃ (p : Prime K) (t : ℝ), 0 < t ∧ AtRate v p t := by
  by_cases h : Trivial v
  · exact Or.inl h
  right
  unfold Trivial at h
  push Not at h
  obtain ⟨z, nz, ne⟩ := h
  have bot : center v ≠ ⊥ := by
    intro low
    have mem : z ∈ center v := (v.le_one _).lt_of_ne ne
    rw [low] at mem
    exact nz (Ideal.mem_bot.mp mem)
  let p : Prime K := ⟨center v, centerPrime v, bot⟩
  have hp (a) : a ∈ p.asIdeal ↔ v.val a < 1 := Iff.rfl
  obtain ⟨u, hu⟩ := p.intValuation_exists_uniformizer
  have nu : u ≠ 0 := by
    intro ez
    rw [ez, map_zero] at hu
    exact WithZero.exp_ne_zero hu.symm
  have sm : (v.val u : ℝ) < 1 := by
    rw [← NNReal.coe_one, NNReal.coe_lt_coe]
    apply (hp _).mp
    rw [← p.intValuation_lt_one_iff_mem, hu]
    simp
  have pos : 0 < (v.val u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (faithful _ nu))
  refine ⟨p, -log (v.val u), neg_pos.mpr (log_neg pos sm), ?_⟩
  intro a na
  let m := (p.ord (a : K)).toNat
  have hm : (m : ℤ) = p.ord (a : K) := Int.toNat_of_nonneg (p.ord_algebraMap_nonneg a)
  have eq : p.intValuation a = p.intValuation (u ^ m) := by
    rw [map_pow, hu, ← p.valuation_of_algebraMap (K := K),
      p.valuation_eq_exp_neg_ord (by simpa using na)]
    rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one, hm]
  rw [equalValue v p hp (pow_ne_zero _ nu) eq, map_pow, NNReal.coe_pow, ← hm]
  push_cast
  rw [show -(-log (v.val u) * (m : ℝ)) = (m : ℝ) * log (v.val u) by ring,
    Real.exp_nat_mul, Real.exp_log pos]

end V88.Places
