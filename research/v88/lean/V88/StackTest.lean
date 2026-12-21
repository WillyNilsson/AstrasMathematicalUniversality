import V88.StackBound

/-! A sequence of finite weighted tests. The inputs can be arbitrary
finite sets at each level, with no bound on their cardinalities. -/

namespace V88.Records

open Filter Topology Real Finset

theorem stack_test {ι : Type} (s : ℕ → Finset ι) (n T : ι → ℝ)
    (Y r : ℕ → ι → ℝ) (z : ℕ → ℝ) (h u B C q : ℝ)
    (hb : 0 < B) (hq : 0 < q)
    (mass : ∀ m : ℕ, ∑ i ∈ s m, n i = (m:ℝ)+1)
    (rates : ∀ m, ∑ i ∈ s m, n i*r m i = z m)
    (nn : ∀ i, 0 ≤ n i)
    (low : ∀ m, ∀ i ∈ s m, T i+r m i ≤ Y m i)
    (high : ∀ m : ℕ, ∀ i ∈ s m,
      Y m i ≤ softPair B (C - q*(m+1:ℝ) + (T i+r m i)) (T i+r m i))
    (mon : Antitone (fun m => ∑ i ∈ s m, n i*(T i-h))) :
    let A := fun m => ∑ i ∈ s m, n i*(T i-h)
    let L := fun m => (∑ i ∈ s m, n i*(Y m i-u))-z m
    ((∀ m, 0 ≤ A m) ↔ IsGLB (Set.range fun m : ℕ => L m / (m+1:ℝ)) (-(u-h))) ∧
    ((∀ m, 0 ≤ A m) ↔ ∀ m : ℕ, z m - ((m:ℝ)+1)*(u-h) ≤ ∑ i ∈ s m, n i*(Y m i-u)) ∧
    (∀ a, Tendsto A atTop (𝓝 a) →
       Tendsto (fun m : ℕ => 2 * L m - L (2*m+1)) atTop (𝓝 a)) := by
  intro A L
  let e (m : ℕ) := L m+(m+1:ℝ)*(u-h)-A m
  have eq (m : ℕ) : L m+(m+1:ℝ)*(u-h)=A m+e m := by unfold e; ring
  have bd (m : ℕ) : 0 ≤ e m ∧ e m ≤ (m+1:ℝ)*B*exp ((C-q*(m+1:ℝ))/B) := by
    rw [mul_assoc]
    apply budget (s m) n T (Y m) (r m) h u (z m) (m+1) _ (mass m) (rates m)
      (fun i _ => nn i) (low m)
    intro i hi
    apply (high m i hi).trans
    apply small_tail hb
    linarith
  have he (m : ℕ) := (bd m).1
  have small : Tendsto e atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (error_limit B C q hb hq) he (fun m => (bd m).2)
  refine ⟨formula A L e (u-h) eq he small mon, ?_, fun _ ha =>
    intercept A L e (u-h) eq small ha⟩
  rw [lower_test A L e (u-h) eq he small mon]
  apply forall_congr'
  intro m
  dsimp only [L]
  constructor <;> intro H <;> linarith

end V88.Records
