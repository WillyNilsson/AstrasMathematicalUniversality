import V88.MatchTest

/-! A doubled, polarized Lagrange identity. Work over an arbitrary
commutative ring without dividing by two. The ordered pairs include
both signs and the zero diagonal. -/
namespace V88.Tight
open Finset

variable {A V S : Type} [Fintype A] [AddCommGroup V] [CommRing S]

theorem lagrange (z f g : A → S) :
    2 * ((∑ i, z i * f i) * (∑ i, z i * g i)) +
      (∑ i, ∑ j, (z i * f j - z j * f i) * (z i * g j - z j * g i)) =
    2 * (∑ i, (z i)^2) * (∑ i, f i * g i) := by
  have h : (∑ i, ∑ j, (z i * f j - z j * f i) * (z i * g j - z j * g i)) =
       (∑ i, ∑ j, ((z i)^2 * (f j * g j) + f i * g i * (z j)^2 -
          (z i * f i) * (z j * g j) - (z i * g i) * (z j * f j))) := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [h]
  simp only [sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum]
  ring

abbrev Part (A : Type) := Bool ⊕ (A × A)

def row (a : A → V) (z : A → ℤ) := ∑ i, z i • a i

def block (a : A → V) (z : A → ℤ) : Part A → V :=
  Sum.elim (fun _ => row a z) (fun p => z p.1 • a p.2 - z p.2 • a p.1)

theorem identity (a : A → V) (z : A → ℤ) (L M : V →+ S) :
    ∑ i, L (block a z i) * M (block a z i) =
    2 * (∑ i, (z i : S)^2) * ∑ i, L (a i) * M (a i) := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,block,row,
    Sum.elim_inl,Sum.elim_inr,map_sum,map_zsmul,map_sub,zsmul_eq_mul,← two_mul]
  exact lagrange (fun i => (z i:S)) (fun i => L (a i)) (fun i => M (a i))

end V88.Tight
