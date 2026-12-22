import V88.WalshPrice

/-! Four independent monomial maps per label. Read their permutations
backwards, from output indices to input indices. -/
namespace V88.Relabel
open Finset
noncomputable section

variable {r : ℕ}

def input (i j k l : Words r) := if i = j ∧ k = l then realW i k else 0
def target (i j k l : Words r) : ℝ := if i = j ∧ k = l then 1 else 0

def image (t : Term (Words r)) (i j k l : Words r) :=
  (t.left i).re * input (t.row i) (t.row j) k l * (t.right k).re

theorem sign_real {z : ℂ} (h : z^2 = 1) : (z.re : ℂ) = z ∧ |z.re| = 1 := by
  rcases sq_eq_one_iff.mp h with e|e <;> simp [e]

theorem exact_relabel (hr : r ≠ 0) :
    ∃ t : Fin (2^(r+1)-1) → Term (Words r),
      (∀ s x, |((t s).left x).re| = 1 ∧ |((t s).right x).re| = 1) ∧
      ∀ i j k l, (∑ s, image (t s) i j k l) = target i j k l := by
  obtain ⟨t,h⟩ := signed_sum hr
  refine ⟨t,fun s x => ⟨(sign_real ((t s).left_sq x)).2,
    (sign_real ((t s).right_sq x)).2⟩,?_⟩
  intro i j k l
  by_cases h0 : i = j ∧ k = l
  · obtain ⟨rfl,rfl⟩ := h0
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,image,input,target,and_self,ite_true,
      Complex.ofReal_mul,Complex.ofReal_one,as_real]
    have he (s) := (sign_real ((t s).left_sq i)).1
    have hg (s) := (sign_real ((t s).right_sq k)).1
    simp_rw [he,hg]
    exact h i k
  · simp [image,input,target,h0]

structure Leg (r : ℕ) where
  perm : Equiv.Perm (Words r)
  coeff : Words r → ℝ
  budget : ℝ
  bound : ∀ i, |coeff i| ≤ budget

structure Label (r : ℕ) where
  a : Leg r
  b : Leg r
  c : Leg r
  d : Leg r

def Label.act (t : Label r) (i j k l : Words r) :=
  (t.a.coeff i * t.b.coeff j) *
    input (t.a.perm i) (t.b.perm j) (t.c.perm k) (t.d.perm l) * (t.c.coeff k * t.d.coeff l)

def join (a b : Leg r) (i : Words r) :=
  if a.perm i = b.perm i then a.coeff i * b.coeff i else 0

theorem join_bound (a b : Leg r) (i : Words r) : |join a b i| ≤ a.budget * b.budget := by
  have hh := mul_le_mul (a.bound i) (b.bound i) (abs_nonneg _)
    ((abs_nonneg _).trans (a.bound i))
  rw [← abs_mul] at hh
  unfold join
  split
  · exact hh
  · rw [abs_zero]
    exact (abs_nonneg _).trans hh

def Label.restrict (t : Label r) : Weighted r :=
  ⟨t.a.perm,t.c.perm,join t.a t.b,join t.c t.d,t.a.budget*t.b.budget,
    t.c.budget*t.d.budget,join_bound t.a t.b,join_bound t.c t.d⟩

theorem read (t : Label r) (i k : Words r) : t.restrict.entry i k = t.act i i k k := by
  by_cases a : t.a.perm i = t.b.perm i <;> by_cases b : t.c.perm k = t.d.perm k <;>
    simp [Label.restrict,Weighted.entry,join,Label.act,input,a,b]

variable {S : Type} [Fintype S]

theorem four_budget (f : S → Label r) {m e : ℝ}
    (hm : (2:ℝ)^r * (1-e) + 1 + e ≤ m)
    (h : ∀ i j k l, ∃ (z : ℤ) (u : ℝ), |u| ≤ e ∧
      target i j k l = (∑ s, (f s).act i j k l) + m*z + u) :
    (2:ℝ)^r * (1-e) ≤
      ∑ s, ((f s).a.budget*(f s).b.budget)*((f s).c.budget*(f s).d.budget) := by
  apply both_errors (fun s => (f s).restrict) hm
  intro i k
  simpa only [output,read,target,and_self,ite_true] using h i i k k

end
end V88.Relabel
