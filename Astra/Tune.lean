module

public import Astra.LineLift

/-!
# Interpolating between dyadic multiples

First round the target up by a power of two. At each step, exchange
a factor z^400 of that scale for an extra dimension over the q symbols.
Within z steps the resulting size drops by a factor at least two.
-/
@[expose] public section

namespace Astra.Hamming
open Astra.Alphabet
open scoped Classical
noncomputable section

variable {b n m u q s z p h t v w j : ℕ}

theorem firstMultiple (mp : 0 < m) (lo : m*2^u ≤ n) :
    ∃ v, u < v ∧ n < m*2^v ∧ m*2^v ≤ 2*n := by
  have large : ∃ v, n < m*2^v := ⟨n,Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_left _ mp)⟩
  let v := Nat.find large
  have up : n < m*2^v := Nat.find_spec large
  have gt : u < v := by
    by_contra! h
    exact up.not_ge ((Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide) h)).trans lo)
  have f : m*2^(v-1) ≤ n := le_of_not_gt (Nat.find_min large (show v-1 < v by omega))
  refine ⟨v,gt,up,?_⟩
  have e : 2^v = 2^(v-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  rw [e];linarith only [f]

theorem halfStep (r : Rough z q) (zp : 0 < z) : 2*q^z ≤ (z^400)^z := by
  have bern (l : ℕ) : (z+l)*z^l ≤ z*(z+1)^l := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ,pow_succ]
      have h : (z+(l+1))*z ≤ (z+l)*(z+1) := by nlinarith
      linarith only [Nat.mul_le_mul_right (z+1) ih,Nat.mul_le_mul_right (z^l) h]
  have e : 2*z^z ≤ (z+1)^z := by
    apply Nat.le_of_mul_le_mul_left _ zp
    linarith only [bern z]
  have f := Nat.pow_le_pow_left r.upper z
  rw [mul_pow,mul_pow] at f
  apply Nat.le_of_mul_le_mul_left _ (show 0 < z^z by positivity)
  linarith only [f,Nat.mul_le_mul_right (q^z) e]

theorem steps (r : Rough z q) (zp : 0 < z)
    (hi : n < m*(z^400)^z) (lo : m*(z^400)^z ≤ 2*n) :
    ∃ i, i ≤ z ∧ m*(q^i*(z^400)^(z-i)) ≤ n ∧ z*n < (z+3)*(m*(q^i*(z^400)^(z-i))) := by
  let cost := fun i => m*(q^i*(z^400)^(z-i))
  have small : ∃ i, cost i ≤ n := by
    refine ⟨z,?_⟩
    simp only [cost,Nat.sub_self,pow_zero,mul_one]
    linarith only [Nat.mul_le_mul_left m (halfStep r zp),lo]
  let i := Nat.find small
  have e : i ≤ z := by
    apply Nat.find_min' small
    simp only [cost,Nat.sub_self,pow_zero,mul_one]
    linarith only [Nat.mul_le_mul_left m (halfStep r zp),lo]
  have ok : cost i ≤ n := Nat.find_spec small
  have ip : 0 < i := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at ok
    simp only [cost,pow_zero,one_mul,Nat.sub_zero] at ok
    omega
  have prev : n < cost (i-1) := lt_of_not_ge (Nat.find_min small (show i-1 < i by omega))
  have eq : cost (i-1)*q = cost i*z^400 := by
    unfold cost
    have d : z-(i-1)=z-i+1 := by omega
    rw [d,pow_succ]
    have qid : q^i = q^(i-1)*q := by rw [←pow_succ,Nat.sub_add_cancel ip]
    rw [qid]
    ring
  refine ⟨i,e,ok,?_⟩
  change z*n < (z+3)*cost i
  apply Nat.lt_of_mul_lt_mul_left (a:=z^400)
  have f := Nat.mul_le_mul_left (cost (i-1)) r.lower
  have l := Nat.mul_lt_mul_of_pos_left prev (show 0 < z*z^400 by positivity)
  linarith only [f,l,congrArg (fun x => (z+3)*x) eq]

def tuneThreshold (j : ℕ) := 2^(401*j*2^j)

theorem initialRoom (r : Rough z q) (big : 8192 ≤ z) (sz : z=2^j)
    (large : tuneThreshold j ≤ n) :
    ((z+1000)*prepBase j*q^3*(z^400)^z)*2^(3*j) ≤ z*n := by
  have zp : 0 < z := by omega
  have a : z+1000 ≤ z^2 := by nlinarith
  have b : prepBase j ≤ z^3 := by
    rw [(prepDyadic sz).1,show z^3 = z*z^2 by ring];exact Nat.mul_le_mul_right _ (by omega)
  have d : 2^(3*j)=z^3 := by rw [sz,mul_comm,pow_mul]
  have lo : tuneThreshold j = z^(401*z) := by
    unfold tuneThreshold
    rw [←sz,sz,←pow_mul]
    congr 1
    ring
  rw [lo] at large
  rw [d]
  have up := Nat.pow_le_pow_left (r.size zp) 3
  calc
    _ ≤ (z^2*z^3*(z^400)^3*(z^400)^z)*z^3 := by gcongr
    _ = z^(2+3+400*3+400*z+3) := by
      rw [←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add,←pow_add]
    _ ≤ z^(401*z) := Nat.pow_le_pow_right zp (by omega)
    _ ≤ z*n := large.trans (Nat.le_mul_of_pos_left _ zp)

theorem tuning (r : Rough z q) (big : 8192 ≤ z) (sz : z=2^j)
    (large : tuneThreshold j ≤ n) :
    ∃ s v, 3 ≤ s ∧ 3*j < v ∧
      (z+1000)*(prepBase j*(q^s*2^v)) ≤ z*n ∧
      z*(n+1) ≤ (z+1005)*(prepBase j*(q^s*2^v)) := by
  have zp : 0 < z := by omega
  have qp := r.positive
  have bp : 0 < prepBase j := by unfold prepBase;positivity
  let M := (z+1000)*prepBase j*q^3
  have mp : 0 < M*(z^400)^z := by unfold M;positivity
  obtain ⟨v,gt,hi,lo⟩ := firstMultiple mp (initialRoom r big sz large)
  rw [mul_right_comm M] at hi lo
  obtain ⟨i,le,up,dn⟩ := steps r zp hi lo
  let w := v+j*400*(z-i)
  let V := prepBase j*(q^(3+i)*2^w)
  have eq : M*2^v*(q^i*(z^400)^(z-i))=(z+1000)*V := by
    have pow : 2^w = 2^v*(z^400)^(z-i) := by
      unfold w
      rw [pow_add,pow_mul 2 (j*400),pow_mul,←sz]
    unfold M V
    rw [pow,pow_add]
    ring
  rw [eq] at up dn
  have above : z ≤ V := by
    have x : z ≤ prepBase j := by rw [(prepDyadic sz).1];nlinarith
    exact x.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have e : (z+3)*(z+1000) ≤ z*(z+1004) := by nlinarith
  have high : z*n < (z+1004)*V := by
    apply Nat.lt_of_mul_lt_mul_left (a:=z)
    linarith only [dn,Nat.mul_le_mul_right V e]
  refine ⟨3+i,w,by omega,by unfold w;omega,up,?_⟩
  change z*(n+1) ≤ (z+1005)*V
  linarith only [high,above]

end
end Astra.Hamming
