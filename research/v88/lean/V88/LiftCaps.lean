import V88.PlaceBalance
import V88.Upgrade

/-! Conditional common attainment theorem, using only the two estimates
on a signed boundary as analytic inputs in the last hypothesis. -/

namespace V88.Ports

theorem improve {T C X V : Type*} [Monoid T] [Monoid C] [TopologicalSpace X]
    [Fintype V] {K : Set X} (hk : IsCompact K) (code : C →* T)
    (out : T → X → ℝ) (base : T → ℝ) (w r : C → ℝ) (env : T → ℝ)
    (co : ∀ t, Continuous (out t))
    (ot : ∀ a b x, out (a*b) x = out a x + out b x)
    (bt : ∀ a b, base (a*b) = base a + base b)
    (wc : ∀ a b, w (a*b) = w a + w b) (rc : ∀ a b, r (a*b) = r a + r b)
    (bound : ∀ c x, x ∈ K → out (code c) x ≤ w c + r c)
    (mix : ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
      ∃ z ∈ K, ∀ t, out t z = a * out t x + b * out t y)
    (att : ∀ t, ∃ x ∈ K, env t ≤ out t x)
    (n : V → ℝ) (i : V) (weights : ∑ v, n v = 1)
    (nn : ∀ v, 0 ≤ n v) (pos : 0 < n i)
    (test : ∀ t c, ∀ u : ℝ, 0 < u → ∃ b : ℝ, b ≤ u ∧
      ∀ e : ℝ, 0 < e → ∃ d : V → ℝ, (∀ v, d v ≤ b) ∧ (0 ≤ ∑ v, n v * d v) ∧
        base t + w c + d i ≤ env (t * code c) - r c + b + e) :
    ∃ x ∈ K, (∀ t, base t ≤ out t x) ∧ (∀ c, out (code c) x = w c + r c) := by
  apply V88.Selection.upgrade hk code out base (fun c => w c + r c) env co ot bt _
    bound mix att
  · intro t c
    exact mixed_bound n i _ _ _ _ weights nn pos (test t c)
  · intro a b
    rw [wc, rc]
    ring

end V88.Ports
