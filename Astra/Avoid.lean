module

public import Astra.PrimeBand

/-!
# Counting integers that avoid a set of small prime divisors

We count on an arbitrary interval (a,b], including both floor errors
when it is divided by a prime. All estimates are over the reals.
-/
@[expose] public section

namespace Astra.Alphabet
open Finset
open scoped Classical
noncomputable section

variable {a b k t p : ℕ} {S T : Finset ℕ}

def density (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1-(p:ℝ)⁻¹)
def survivors (S : Finset ℕ) (a b : ℕ) :=
  (Ioc a b).filter (fun x => ∀ p ∈ S, ¬p ∣ x)
def err (S : Finset ℕ) (a b : ℕ) :=
  ((survivors S a b).card:ℝ) - ((b:ℝ)-a)*density S

theorem single_nonneg (p : ℕ) : 0 ≤ 1 - (p:ℝ)⁻¹ := by
  by_cases z : p=0
  · simp [z]
  have h : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  simpa only [one_div] using sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) h |>.trans
    (by norm_num : (1:ℝ)/1 ≤ 1))

theorem density_nonneg (S : Finset ℕ) : 0 ≤ density S :=
  prod_nonneg fun p _ => single_nonneg p

theorem density_insert (h : p ∉ S) : density (insert p S) = (1-(p:ℝ)⁻¹)*density S :=
  prod_insert h

theorem density_le (S : Finset ℕ) : density S ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp [density]
  | @insert p S hp ih =>
    rw [density_insert hp]
    exact (mul_le_of_le_one_left (density_nonneg _) (by simp)).trans ih

theorem density_anti (sub : T ⊆ S) : density S ≤ density T := by
  have eq : density (S \ T) * density T = density S := prod_sdiff sub
  rw [←eq]
  exact mul_le_of_le_one_left (density_nonneg _) (density_le _)

theorem weightBound (S : Finset ℕ) : 1 - weight S ≤ density S := by
  induction S using Finset.induction_on with
  | empty => simp [weight,density]
  | @insert p S hp ih =>
    rw [density_insert hp,show weight (insert p S) = (p:ℝ)⁻¹ + weight S from sum_insert hp]
    have h := mul_le_mul_of_nonneg_left (density_le S) (by positivity : 0 ≤ (p:ℝ)⁻¹)
    linarith

theorem density_rel (sub : T ⊆ S) (w : weight (S \ T) ≤ 1/6) :
    5/6*density T ≤ density S := by
  have e : density (S \ T) * density T = density S := prod_sdiff sub
  rw [←e]
  apply mul_le_mul_of_nonneg_right _ (density_nonneg _)
  linarith only [w,weightBound (S \ T)]

theorem density_floor {N : ℕ} (p : 0 < N) (s : S ⊆ Nat.primesLE N) :
    1 ≤ (N:ℝ)*density S := by
  have telescope (m : ℕ) : 1 = ((m:ℝ)+1)*density (Ioc 1 (m+1)) := by
    induction m with
    | zero => simp [density]
    | succ m ih =>
      have eq : Ioc 1 (m+1+1) = insert (m+1+1) (Ioc 1 (m+1)) := by
        ext t;simp;omega
      rw [eq,density_insert (by simp)]
      push_cast
      rw [←mul_assoc]
      have h : ((m:ℝ)+1+1)*(1-((m:ℝ)+1+1)⁻¹) = m+1 := by field_simp;ring
      rw [h];exact ih
  have sub : S ⊆ Ioc 1 N := by
    intro x h
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp (s h)
    exact mem_Ioc.mpr ⟨prime.two_le,le⟩
  have eq := telescope (N-1)
  rw [show N-1+1=N by omega,Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one,sub_add_cancel] at eq
  exact eq.le.trans (mul_le_mul_of_nonneg_left (density_anti sub) (by positivity))

theorem survivors_anti (sub : T ⊆ S) (a b : ℕ) : survivors S a b ⊆ survivors T a b := by
  intro x hx
  obtain ⟨mem,h⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem,fun p hp => h p (sub hp)⟩

theorem survivors_insert (hp : p.Prime) (fresh : p ∉ S)
    (ps : ∀ q ∈ S, Nat.Prime q) (a b : ℕ) :
    (survivors (insert p S) a b).card + (survivors S (a/p) (b/p)).card =
      (survivors S a b).card := by
  have eq : survivors (insert p S) a b = (survivors S a b).filter (fun x => ¬p ∣ x) := by
    ext x; simp [survivors];tauto
  have split := card_filter_add_card_filter_not (s:=survivors S a b) (fun x => p ∣ x)
  rw [eq,add_comm]
  suffices hh : (survivors S (a/p) (b/p)).card =
      ((survivors S a b).filter (fun x => p ∣ x)).card by rw [hh];exact split
  apply card_bij (fun i _ => i*p)
  · intro i hi
    obtain ⟨mem,h⟩ := mem_filter.mp hi
    obtain ⟨lo,up⟩ := mem_Ioc.mp mem
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨(Nat.div_lt_iff_lt_mul hp.pos).mp lo,(Nat.le_div_iff_mul_le hp.pos).mp up⟩,?_⟩,
      dvd_mul_left _ _⟩
    intro q hq dvd
    have pq := ps q hq
    have same := (Nat.prime_dvd_prime_iff_eq pq hp).mp ((pq.dvd_mul.mp dvd).resolve_left (h q hq))
    exact fresh (same ▸ hq)
  · intro i _ j _ eq
    exact Nat.eq_of_mul_eq_mul_right hp.pos eq
  · intro y hy
    obtain ⟨mem,dvd⟩ := mem_filter.mp hy
    obtain ⟨i,rfl⟩ := dvd
    obtain ⟨m,h⟩ := mem_filter.mp mem
    obtain ⟨lo,up⟩ := mem_Ioc.mp m
    rw [mul_comm] at lo up
    exact ⟨i,mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp.pos).mpr lo,
      (Nat.le_div_iff_mul_le hp.pos).mpr up⟩,fun q hq dv => h q hq (dvd_mul_of_dvd_right dv _)⟩,
      mul_comm i p⟩

theorem divWindow (hp : 0 < p) (a b : ℕ) :
    |(((b/p:ℕ):ℝ)-((a/p:ℕ):ℝ)) - ((b:ℝ)-a)*(p:ℝ)⁻¹| ≤ 1 := by
  have pos : (0:ℝ) < p := by exact_mod_cast hp
  have low (x : ℕ) : ((x/p:ℕ):ℝ)*p ≤ x := by exact_mod_cast Nat.div_mul_le_self x p
  have hi (x : ℕ) : (x:ℝ) < (((x/p:ℕ):ℝ)+1)*p := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (x/p))
  rw [←div_eq_mul_inv,abs_le]
  constructor
  · field_simp
    linarith only [low a,hi b]
  · field_simp
    linarith only [low b,hi a]

theorem err_insert (hp : p.Prime) (fresh : p ∉ S) (ps : ∀ q ∈ S, Nat.Prime q) (a b : ℕ) :
    |err (insert p S) a b| ≤ |err S a b| + |err S (a/p) (b/p)| + 1 := by
  have e := congrArg (Nat.cast (R:=ℝ)) (survivors_insert hp fresh ps a b)
  rw [Nat.cast_add] at e
  have w := abs_le.mp (divWindow hp.pos a b)
  have x := mul_le_mul_of_nonneg_right w.1 (density_nonneg S)
  have y := mul_le_mul_of_nonneg_right w.2 (density_nonneg S)
  have l := le_abs_self (err S a b)
  have r := neg_le_abs (err S a b)
  have h := le_abs_self (err S (a/p) (b/p))
  have g := neg_le_abs (err S (a/p) (b/p))
  rw [abs_le]
  unfold err at *
  rw [density_insert fresh]
  constructor <;> linarith only [e,x,y,l,r,h,g,density_le S]

end
end Astra.Alphabet
