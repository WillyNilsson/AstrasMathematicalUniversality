module

public import Astra.Tolerances

/-!
# Signed interval estimates

Dividing by a prime exchanges the roles of the lower and upper bounds.
We keep both endpoints of the divided interval and charge a unit for
their rounding in the equation for the main term.
-/
@[expose] public section

namespace Astra.Alphabet.Fine
open Finset
open scoped Classical
noncomputable section

variable {a b k i p H : ℕ} {S T U : Finset ℕ} {σ A E R : ℝ}

def Side (H k i : ℕ) (σ A : ℝ) : Prop := ∀ S ⊆ primes k, ∀ a b : ℕ, a ≤ b →
  σ*err S a b ≤ A*((b:ℝ)-a)*density S + budget H k i

theorem trivial_lower (H k i : ℕ) : Side H k i (-1) 1 := by
  intro S s a b _
  have x : 0 ≤ budget H k i := by unfold budget;positivity
  unfold err
  linarith only [x,Nat.cast_nonneg (α:=ℝ) (survivors S a b).card]

theorem signed_insert (sign : |σ| ≤ 1) (hp : Nat.Prime p) (fresh : p ∉ S)
    (ps : ∀ q ∈ S, Nat.Prime q) (a b : ℕ) :
    σ*err (insert p S) a b ≤ σ*err S a b + -σ*err S (a/p) (b/p) + 1 := by
  have e := congrArg (Nat.cast (R:=ℝ)) (survivors_insert hp fresh ps a b)
  rw [Nat.cast_add] at e
  have w := divWindow hp.pos a b
  have bound : |σ*((((b/p:ℕ):ℝ)-((a/p:ℕ):ℝ))-((b:ℝ)-a)*(p:ℝ)⁻¹)*density S| ≤ 1 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (density_nonneg _)]
    exact (mul_le_of_le_one_left (density_nonneg _)
      ((mul_le_of_le_one_left (abs_nonneg _) sign).trans w)).trans (density_le _)
  unfold err
  rw [density_insert fresh]
  have h := congrArg (fun x : ℝ => σ*x) e
  linarith only [h,(abs_le.mp bound).1]

theorem signed_band (sign : |σ| ≤ 1) (nn : 0 ≤ A) (ma : A ≤ 99)
    (ih : Side H k (i-8) (-σ) A)
    (s : T ∪ U ⊆ primes k) (dis : Disjoint T U) (ab : a ≤ b) :
    σ*err (T ∪ U) a b ≤ σ*err T a b + A*((b:ℝ)-a)*density T * weight U +
      (U.card:ℝ) * (budget H k (i-8)+100) := by
  induction U using Finset.induction_on with
  | empty => simp [weight]
  | @insert p U fresh step =>
    have del : T ∪ U ⊆ primes k := (union_subset_union_right (subset_insert p U)).trans s
    have ds := disjoint_insert_right.mp dis
    have prev := step del ds.2
    have hp := (Nat.mem_primesLE.mp (s (mem_union_right T (mem_insert_self _ _)))).2
    have div := ih (T ∪ U) del (a/p) (b/p) (Nat.div_le_div_right ab)
    have rem := signed_insert sign hp (show p ∉ T ∪ U by simp [ds.1,fresh])
      (fun x hx => (Nat.mem_primesLE.mp (del hx)).2) a b
    have win := (abs_le.mp (divWindow hp.pos a b)).2
    have bound : A*(((b/p:ℕ):ℝ)-((a/p:ℕ):ℝ))*density (T ∪ U) ≤
        A*((b:ℝ)-a)*density T*(p:ℝ)⁻¹ + 99 := by
      have nd := sub_nonneg.mpr (Nat.cast_le.mpr (Nat.div_le_div_right (c:=p) ab) :
        ((a/p:ℕ):ℝ) ≤ ((b/p:ℕ):ℝ))
      have h := mul_le_mul_of_nonneg_left
        (density_anti (subset_union_left (s₂:=U) (s₁:=T))) (mul_nonneg nn nd)
      have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left win nn) (density_nonneg T)
      have h'' := (mul_le_of_le_one_right nn (density_le T)).trans ma
      linarith only [h,h',h'']
    rw [union_insert,card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one,
      show weight (insert p U) = (p:ℝ)⁻¹ + weight U from sum_insert fresh]
    linarith only [rem,prev,div,bound]

theorem combine (start : 2 ≤ i) (big : 1000000 ≤ k) (s : S ⊆ primes k)
    (nn : 0 ≤ A) (ep : 0 ≤ E)
    (rec : 100*(cap i:ℝ)*R+101*(E+A) ≤ 100*(cap i:ℝ)*E) :
    R*density (S ∩ primes (next k i)) +
      A*density (S ∩ primes (next k i))*weight (S \ (S ∩ primes (next k i))) ≤ E*density S := by
  let T := S ∩ primes (next k i)
  have sub : T ⊆ S := inter_subset_left
  have b := band big start s
  have pos : 0 < 100*(cap i:ℝ) := by
    have q : 0 < cap i := by unfold cap;omega
    positivity
  have e : R+(A+E)*weight (S \ T) ≤ E := by
    apply (mul_le_mul_iff_right₀ pos).mp
    unfold T
    linarith only [rec,mul_le_mul_of_nonneg_right b (add_nonneg ep nn)]
  have q : (1-weight (S \ T))*density T ≤ density S := by
    have eq : density (S \ T) * density T = density S := prod_sdiff sub
    exact (mul_le_mul_of_nonneg_right (weightBound _) (density_nonneg _)).trans_eq eq
  change R*density T + A*density T*weight (S \ T) ≤ _
  linarith only [mul_le_mul_of_nonneg_right e (density_nonneg T),
    mul_le_mul_of_nonneg_left q ep]

theorem winStep (high : 10 ≤ i) (big : 1000000 ≤ k)
    (sign : |σ| ≤ 1) (nn : 0 ≤ A) (ma : A ≤ 99) (ep : 0 ≤ E)
    (rec : 100*(cap i:ℝ)*R+101*(E+A) ≤ 100*(cap i:ℝ)*E)
    (small : Side H (next k i) (i+1) σ R) (div : Side H k (i-8) (-σ) A) :
    Side H k i σ E := by
  have start : 2 ≤ i := by omega
  intro S s a b ab
  let T := S ∩ primes (next k i)
  have sub : T ⊆ S := inter_subset_left
  have eq : T ∪ (S \ T) = S := union_sdiff_of_subset sub
  have dis : Disjoint T (S \ T) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have h := signed_band (T:=T) (U:=S \ T) sign nn ma div (by rw [eq];exact s) dis ab
  rw [eq] at h
  have x := small T inter_subset_right a b ab
  have u := combine start big s nn ep rec
  have y := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr (Nat.cast_le.mpr ab : (a:ℝ) ≤ b))
  have bd : (↑(S \ T).card:ℝ) * (budget H k (i-8) + 100) ≤ budget H k i/2 := by
    exact inner high (sdiff_subset.trans s) _
  unfold T at h x bd
  linarith only [h,x,y,bd,outer big start H,
    show 0 ≤ budget H k i by unfold budget;positivity]

end
end Astra.Alphabet.Fine
