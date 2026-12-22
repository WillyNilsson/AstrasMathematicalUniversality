import V88.PrimeMass

/-! The three contributions use the same primitive addition relation.
We compare endpoints by limits, without assuming the abc estimate. -/
namespace V88.Mark
open Finset Real Filter Topology UniqueFactorizationMonoid
noncomputable section

theorem divisor_test (M z k l G : ℕ) (h : M.Coprime z)
    (divides : M ∣ G) (block : G ∣ M^(k+1)) (edge : G ∣ M*z^l) :
    G = M := by
  apply Nat.dvd_antisymm _ divides
  have g : G.Coprime (z^l) :=
    Nat.Coprime.coprime_dvd_left block ((h.pow_left (k+1)).pow_right l)
  exact g.dvd_of_dvd_mul_right edge

lemma mark_product {a b c : ℕ} (co : a.Coprime b) (add : a+b=c) :
    radical (a*b*c) = radical a * radical b * radical c := by
  have ca : a.Coprime c := by rw [← add,Nat.coprime_self_add_right]; exact co
  have cb : b.Coprime c := by rw [← add,Nat.coprime_add_self_right]; exact co.symm
  have x := Nat.coprime_mul_iff_left.mpr ⟨ca,cb⟩
  rw [radical_mul (Nat.coprime_iff_isRelPrime.mp x),
    radical_mul (Nat.coprime_iff_isRelPrime.mp co)]

def combined (a b c : ℕ) (d : ℝ) :=
  (curve a d+curve b d+curve c d) / log 2

def level (c : ℕ) (d : ℝ) := 4*d*curve c d

theorem low {a b c : ℕ} (co : a.Coprime b) (add : a+b=c) :
    Tendsto (combined a b c) (𝓝[>] 0) (𝓝 (log ((radical (a*b*c) : ℕ) : ℝ))) := by
  have hx (n : ℕ) : ((radical n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.radical_pos n).ne'
  have ht := ((radical_end a).add (radical_end b) |>.add (radical_end c)).div_const (log 2)
  rw [mark_product co add,Nat.cast_mul,Nat.cast_mul,Real.log_mul (mul_ne_zero (hx a) (hx b))
    (hx c),Real.log_mul (hx a) (hx b)]
  rw [← add_mul,← add_mul,mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
    at ht
  exact ht

theorem high {c : ℕ} (hc : 0 < c) : Tendsto (level c) atTop (𝓝 (log (c:ℝ))) :=
  height_end hc

theorem compare_iff {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (co : a.Coprime b)
    (add : a+b=c) (q C : ℝ) :
    (∃ h r : ℝ, Tendsto (level c) atTop (𝓝 h) ∧
      Tendsto (combined a b c) (𝓝[>] 0) (𝓝 r) ∧ h ≤ C + q*r) ↔
    log (c:ℝ) ≤ C + q*log ((radical (a*b*c) : ℕ) : ℝ) := by
  have hi := high (c := c) (by omega)
  have lo := low co add
  constructor
  · rintro ⟨h,r,hh,hr,he⟩
    rwa [tendsto_nhds_unique hh hi, tendsto_nhds_unique hr lo] at he
  exact fun h => ⟨_,_,hi,lo,h⟩

end
end V88.Mark
