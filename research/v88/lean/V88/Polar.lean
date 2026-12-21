import V88.Converter

/-! The form on the output is the old form once and a sum of hyperbolic
pairings. This is a bilinear identity, stronger in even characteristic
than just comparing self-pairings. -/

namespace V88.Hyperbolic

open Matrix

variable {R J V W : Type*} [CommRing R] [Fintype J]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (B : V →ₗ[R] V →ₗ[R] W)

theorem sub_dot (v u w : J → V) :
    dot B (v-u) w = dot B v w - dot B u w := by
  simp [dot, Finset.sum_sub_distrib]

theorem dot_sub (v u w : J → V) :
    dot B v (u-w) = dot B v u - dot B v w := by
  simp [dot, Finset.sum_sub_distrib]

def original (x y : Copies J V) :=
  B x.1 y.1 + dot B x.2.1 y.2.1 + dot B x.2.2 y.2.2

def paired (x y : Copies J V) :=
  B x.1 y.1 + dot B x.2.1 y.2.2 + dot B x.2.2 y.2.1

theorem polar [LinearOrder J] (A : Matrix J J R) (h : Aᵀ * A = -1)
    (x y : Copies J V) :
    original B (convert A x) (convert A y) = paired B x y := by
  simp only [original, paired, convert, anti A h B, add_dot, dot_add,
    map_add, LinearMap.add_apply]
  have hc := correction B x.2.2 y.2.2
  simp only [mid, sub_dot, dot_sub, const_dot, dot_const]
  have key : B (total x.2.2) (total y.2.2) =
      dot B (act (K R J) x.2.2) y.2.2 + dot B x.2.2 (act (K R J) y.2.2) -
      dot B x.2.2 y.2.2 := by rw [hc]; abel
  rw [key]
  abel

theorem flip (symm : ∀ a b, B a b = B b a) (u v : J → V) :
    dot B u v = dot B v u := by
  exact Finset.sum_congr rfl fun i _ => symm _ _

end V88.Hyperbolic
