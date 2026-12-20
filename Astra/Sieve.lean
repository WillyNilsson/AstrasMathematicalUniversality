module

public import Astra.Avoid

/-!
# An interval sieve for the alphabet selection

At each stage we discard a band whose reciprocal sum is at most 1/6.
The outer induction shrinks the band limit, while the inner induction
loses a factor two of relative precision at each division. The constants
are deliberately loose. No theorem about primes in short intervals is used.
-/
@[expose] public section

namespace Astra.Alphabet
open Finset
open scoped Classical
noncomputable section

variable {a b k t p : ℕ} {S T U : Finset ℕ}

def tol (t : ℕ) : ℝ := (1/2:ℝ)^t
def cost (k t : ℕ) : ℝ := 2^(4097+2*k*(t+32))

theorem tol_nn (t : ℕ) : 0 ≤ tol t := by unfold tol;positivity
theorem tol_le (t : ℕ) : tol t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem tol_succ (t : ℕ) : tol (t+1) = tol t/2 := by simp [tol,pow_succ,div_eq_mul_inv]
theorem cost_pos (k t : ℕ) : 2 ≤ cost k t := by
  exact le_self_pow₀ (by norm_num) (by omega)

theorem cost_lower (hk : 13 ≤ k) (t : ℕ) :
    4 * cost (k-k/13) (t+1) ≤ cost k t := by
  have e : 2 + (4097+2*(k-k/13)*(t+1+32)) ≤ 4097+2*k*(t+32) := by
    have h : 33*(k-k/13)+1 ≤ 32*k := by omega
    have s := Nat.mul_le_mul_right t (show k-k/13 ≤ k by omega)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
    nlinarith only [s,h]
  unfold cost
  rw [show (4:ℝ) = 2^2 by norm_num,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) e

theorem cost_band (hk : 13 ≤ k) (t : ℕ) (s : S ⊆ primes k) :
    (S.card:ℝ) * (cost k t + 2) ≤ cost k (t+1)/2 := by
  have e : (S.card:ℝ) ≤ 2^k := by exact_mod_cast primesCard s
  have l : (4:ℝ) ≤ 2^k := by
    exact (by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have cp := cost_pos k t
  have eq : cost k (t+1) = 2^k*(2^k*cost k t) := by
    unfold cost
    rw [←pow_add,←pow_add]
    have h : 4097+2*k*(t+1+32)=k+(k+(4097+2*k*(t+32))) := by ring
    rw [h]
  rw [eq]
  calc
    _ ≤ 2^k * (cost k t + 2) := mul_le_mul_of_nonneg_right e (by linarith only [cp])
    _ ≤ 2^k * (2 * cost k t) := mul_le_mul_of_nonneg_left (by linarith only [cp]) (by positivity)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right l (show 0 ≤ (2:ℝ)^k * cost k t from
        mul_nonneg (by positivity) (by linarith only [cp]))
      linarith only [h]

theorem small_error (ps : ∀ p ∈ S, Nat.Prime p) (ab : a ≤ b) :
    |err S a b| + 1 ≤ 2^S.card := by
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    simp [err,survivors,density,Nat.cast_sub ab]
  | @insert p S hp ih =>
    have prime := ps p (mem_insert_self _ _)
    have sub : ∀ x ∈ S, Nat.Prime x := fun x hx => ps x (mem_insert_of_mem hx)
    have x := ih sub ab
    have y := ih sub (Nat.div_le_div_right (c:=p) ab)
    rw [card_insert_of_notMem hp,pow_succ]
    linarith only [err_insert prime hp sub a b,x,y]

def Estimate (k t : ℕ) : Prop := ∀ S ⊆ primes k, ∀ a b : ℕ, a ≤ b →
  |err S a b| ≤ tol t*((b:ℝ)-a)*density S + cost k t

theorem base_estimate (hk : k < 13) (t : ℕ) : Estimate k t := by
  intro S s a b ab
  have u := small_error (S:=S) (fun _ h => (Nat.mem_primesLE.mp (s h)).2) ab
  have e : S.card ≤ 4097+2*k*(t+32) := by
    have h := (primesCard s).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 12 by omega))
    omega
  have v : (2:ℝ)^S.card ≤ cost k t := pow_le_pow_right₀ (by norm_num) e
  have w := mul_nonneg (mul_nonneg (tol_nn t) (sub_nonneg.mpr (Nat.cast_le.mpr ab : (a:ℝ) ≤ b)))
    (density_nonneg S)
  linarith only [u,v,w]

theorem band_error (ih : Estimate k t) (s : T ∪ U ⊆ primes k) (dis : Disjoint T U)
    (ab : a ≤ b) :
    |err (T ∪ U) a b| ≤ |err T a b| + tol t*((b:ℝ)-a)*density T * weight U +
      (U.card:ℝ) * (cost k t+2) := by
  induction U using Finset.induction_on with
  | empty => simp [weight]
  | @insert p U fresh step =>
    have del : T ∪ U ⊆ primes k := (union_subset_union_right (subset_insert p U)).trans s
    have ds := disjoint_insert_right.mp dis
    have prev := step del ds.2
    have hp := (Nat.mem_primesLE.mp (s (mem_union_right T (mem_insert_self _ _)))).2
    have div := ih (T ∪ U) del (a/p) (b/p) (Nat.div_le_div_right ab)
    have rem := err_insert hp (show p ∉ T ∪ U by simp [ds.1,fresh])
      (fun x hx => (Nat.mem_primesLE.mp (del hx)).2) a b
    have win := (abs_le.mp (divWindow hp.pos a b)).2
    have bound : tol t*(((b/p:ℕ):ℝ)-((a/p:ℕ):ℝ))*density (T ∪ U) ≤
        tol t*((b:ℝ)-a)*density T*(p:ℝ)⁻¹ + 1 := by
      have nd := sub_nonneg.mpr (Nat.cast_le.mpr (Nat.div_le_div_right (c:=p) ab) :
        ((a/p:ℕ):ℝ) ≤ ((b/p:ℕ):ℝ))
      have h := mul_le_mul_of_nonneg_left
        (density_anti (subset_union_left (s₂:=U) (s₁:=T))) (mul_nonneg (tol_nn t) nd)
      have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left win (tol_nn t)) (density_nonneg T)
      have h'' := (mul_le_of_le_one_left (density_nonneg T) (tol_le t)).trans (density_le T)
      linarith only [h,h',h'']
    rw [union_insert,card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one,
      show weight (insert p U) = (p:ℝ)⁻¹ + weight U from sum_insert fresh]
    linarith only [rem,prev,div,bound]

theorem sieve (k t : ℕ) : Estimate k t := by
  induction k using Nat.strong_induction_on generalizing t with
  | ind k smaller =>
    by_cases small : k < 13
    · exact base_estimate small t
    have big : 13 ≤ k := by omega
    let j := k - k/13
    have less : j < k := by unfold j;omega
    have shrink (S : Finset ℕ) (t a b : ℕ) (ab : a ≤ b) :
        |err (S ∩ primes j) a b| ≤ tol t/2 * ((b:ℝ)-a)*density (S ∩ primes j) + cost k t/4 := by
      have u := smaller j less (t+1) (S ∩ primes j) inter_subset_right a b ab
      rw [tol_succ] at u
      have v : 4 * cost j (t+1) ≤ cost k t := cost_lower big t
      linarith only [u,v]
    induction t with
    | zero =>
      intro S s a b ab
      let T := S ∩ primes j
      have sub : T ⊆ S := inter_subset_left
      have e : |err T a b| ≤ 1/2*((b:ℝ)-a)*density T + cost k 0/4 := by
        simpa only [tol,pow_zero] using shrink S 0 a b ab
      have less := (card_le_card (survivors_anti sub a b))
      have c : ((survivors S a b).card:ℝ) ≤ (survivors T a b).card := by exact_mod_cast less
      have p := mul_le_mul_of_nonneg_left (density_rel sub (thinBand big s))
        (sub_nonneg.mpr (Nat.cast_le.mpr ab : (a:ℝ) ≤ b))
      have q := (abs_le.mp e).2
      have p' := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ab : (a:ℝ) ≤ b))
        (density_nonneg T)
      unfold err at q ⊢
      rw [abs_le,show tol 0 = 1 by simp [tol]]
      constructor <;> linarith only [q,c,p,p',cost_pos k 0,Nat.cast_nonneg (α:=ℝ)
        (survivors S a b).card]
    | succ t ih =>
      intro S s a b ab
      let T := S ∩ primes j
      have sub : T ⊆ S := inter_subset_left
      have eq : T ∪ (S \ T) = S := union_sdiff_of_subset sub
      have dis : Disjoint T (S \ T) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
      have h := band_error (T:=T) (U:=S \ T) ih (by rw [eq];exact s) dis ab
      rw [eq] at h
      have e : |err T a b| ≤ tol (t+1)/2*((b:ℝ)-a)*density T + cost k (t+1)/4 :=
        shrink S _ a b ab
      have w : weight (S \ T) ≤ 1/6 := thinBand big s
      have up := cost_band big t (show S \ T ⊆ primes k from sdiff_subset.trans s)
      have norm := sub_nonneg.mpr (Nat.cast_le.mpr ab : (a:ℝ) ≤ b)
      have l := mul_le_mul_of_nonneg_left w
        (mul_nonneg (mul_nonneg (tol_nn t) norm) (density_nonneg T))
      have d := mul_le_mul_of_nonneg_left (density_rel sub w)
        (mul_nonneg (tol_nn t) norm)
      rw [tol_succ] at e ⊢
      linarith only [h,e,up,l,d,cost_pos k (t+1)]

end
end Astra.Alphabet
