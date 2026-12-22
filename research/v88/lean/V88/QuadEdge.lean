import V88.QuadFee
import V88.TileSize

/-! The boundary charge is paid after the count pairs are recombined. -/
namespace V88.GridPrice
open Finset Tile Real ReverseCut
noncomputable section

attribute [local instance] Tile.blockFin
variable {I A : Type} [CommRing A] {L : ℕ}

theorem close {k : ℕ} {u r g s D x w : ℝ} (pu : 0 < u) (pr : 0 ≤ r)
    (pg : g < 1) (hg : (2:ℝ)^k*r = g)
    (paid : x*L*u+104*log (L+1:ℝ) ≤ D*s*L)
    (tilted : w ≤ (L*(4*r*u-r*D*s) + 52*(2*r*log (L+1:ℝ)))*((2:ℝ)^k)^2) :
    w + edges (2^k) (L*u) r ≤
      (4-(g*x-2*g^2/(3*(1-g))))*2^k*L*u := by
  have pm : ((2^k:ℕ):ℝ)*r = g := by simpa using hg
  have e := edge_simple (2^k) (show 0 ≤ (L:ℝ)*u by positivity) pg pm
  push_cast at e
  have core : w ≤ (4*g-g*x)*2^k*L*u := by
    rw [← hg]
    linarith only [tilted,mul_le_mul_of_nonneg_right paid
      (show 0 ≤ r*((2:ℝ)^k)^2 by positivity)]
  linarith only [core,e]

theorem complete {k : ℕ} {u r g s D x z y a b : ℝ} (pu : 0 < u) (pr : 0 < r)
    (pd : 0 < D) (pg : g < 1) (hg : (2:ℝ)^k*r = g)
    (paid : x*L*u+104*log (L+1:ℝ) ≤ D*s*L)
    (P : Rule I A L (2*r*log (L+1:ℝ))) (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hz : 0 ≤ z) (hy : y ≤ 0) (test : factor p a b z y ≤ exp (-s))
    (f : Block (Words L → I → A) (2*k)) (loc : checks P p (4*r*u) (r*D) (2*k) f)
    (nz : kept tag L (2*k) a b f ≠ 0) :
    P.cost (2*k) (kept tag L (2*k) a b f) + edges (2^k) (L*u) r ≤
      (4-(g*x-2*g^2/(3*(1-g))))*2^k*L*u :=
  close pu pr.le pg hg paid (retained P p hp (mul_pos pr pd) hz hy test k f loc nz)

end
end V88.GridPrice
