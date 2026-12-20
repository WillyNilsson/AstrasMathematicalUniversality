module

public import Astra.PrepPrices
public import Astra.Rigidity

/-!
# Arithmetic obstructions to equality

For t=n-2 the effective volume is (t²+t+2)/2. A tiling forces this
integer to divide a power of two. At long lengths its exponent cannot
be odd. If n-3 is a square the polynomial factors into two integers
too close together to be distinct powers of two.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {n a b : ℕ} {C : Finset (Word n)}

theorem twoPowersGap (ab : a < b) (near : b < 2*a) (dvd : a*b ∣ 2^n) : False := by
  obtain ⟨i,_,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ((dvd_mul_right a b).trans dvd)
  obtain ⟨j,_,f⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ((dvd_mul_left b a).trans dvd)
  rw [e,f] at ab near
  have ij : i < j := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ab
  have le : 2^(i+1) ≤ 2^j := Nat.pow_le_pow_right (by decide) ij
  rw [pow_succ'] at le
  omega

theorem Tight.notSquare (h : Tight C) (np : 8 ≤ n) (eq : n=a^2+3) : False := by
  have large : 3 ≤ a := by
    by_contra! h
    interval_cases a <;> simp at eq <;> omega
  have an : a ≤ a^2 := by nlinarith
  let l := a^2+2-a
  let r := a^2+2+a
  have lv : l+a = a^2+2 := Nat.sub_add_cancel (by omega)
  have size : 2*volume (n-2) 2=l*r := by
    have e : n-2=a^2+1 := by omega
    rw [ballDouble,e]
    unfold r
    nlinarith only [congrArg (fun z : ℕ => z*(a^2+2+a)) lv]
  have dvd : l*r ∣ 2^(n+1) := by
    rw [←size,pow_succ',←h.2,←mul_assoc]
    exact dvd_mul_right _ _
  have gap : 3*a < a^2+2 := by nlinarith
  apply twoPowersGap (a:=l) (b:=r) _ _ dvd <;> unfold r <;> omega

theorem Tight.evenPower (h : Tight C) (np : 8 ≤ n) :
    ∃ k : ℕ, volume (n-2) 2 = 4^k := by
  have dvd : volume (n-2) 2 ∣ 2^n := ⟨C.card,h.2.symm⟩
  obtain ⟨j,_,p⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
  rcases Nat.even_or_odd j with ⟨k,e⟩|⟨k,e⟩
  · exact ⟨k,by rw [p,e,←two_mul,pow_mul];rfl⟩
  let x := 2*(n-2)+1
  let y := 2^(k+2)
  have ey : y^2 = 8*volume (n-2) 2 := by
    unfold y;rw [p,e,←pow_mul,show (k+2)*2=3+(2*k+1) by omega,pow_add];rfl
  have ex : x^2+7 = 8*volume (n-2) 2 := by
    unfold x
    linarith only [ballDouble (n-2)]
  have lt : x < y := by nlinarith
  have large : 8 ≤ x := by unfold x;omega
  nlinarith

theorem Tight.notZeroMod (h : Tight C) (np : 8 ≤ n) (zero : n%3=0) : False := by
  obtain ⟨k,e⟩ := h.evenPower np
  have f : 4^k%3=1 := by
    clear e
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ,Nat.mul_mod,ih]
  have g : (n-2)*(n-2+1)%3=2 := by
    rw [Nat.mul_mod,show (n-2)%3=1 by omega,show (n-2+1)%3=2 by omega]
  have b := ballDouble (n-2)
  omega

theorem Tight.notTwoMod (h : Tight C) (np : 8 ≤ n) (two : n%3=2) : False := by
  have p := exactTwoRounded h.1 two
  rw [←h.2,←mul_assoc] at p
  have pos : 0 < C.card := by
    by_contra! no
    have e := h.2
    rw [show C.card=0 by omega,mul_zero] at e
    exact (by positivity : 0 < (2:ℕ)^n).ne e
  have q := Nat.le_of_mul_le_mul_right p pos
  have b := twoVolume (by omega : 2 ≤ n)
  have v : n-2+1 < volume (n-2) 2 := by
    have k := ballDouble (n-2)
    nlinarith [show 6 ≤ n-2 by omega]
  linarith

end
end Astra.Hamming
