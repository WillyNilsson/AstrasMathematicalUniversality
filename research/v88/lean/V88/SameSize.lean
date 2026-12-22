import V88.SameOutput

/-! A bit budget for the complete array including the last scalar.
The multiplier grows exponentially, rather than doubly exponentially,
with the degree. -/
namespace V88.Repeat

def leafBits (n : ℕ) := 3+2^n*(n+2)
def multiplier (n : ℕ) := 2+(n+1)*leafBits n

theorem inc {m B A : ℕ} (p : 0 < A) (small : m ≤ 2^B) :
    m+1 ≤ 2^(A+B) := by
  have t := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1+B ≤ A+B by omega)
  rw [pow_add _ 1,pow_one] at t
  have := Nat.two_pow_pos B
  omega

theorem budget {n H T A : ℕ} (p : 0 < A)
    (hn : n ≤ 2^A) (hm : n^n*T ≤ 2^A) (ht : T ≤ 2^A) (hh : H ≤ 2^A) :
    factor n T H*peak n T H ≤ 2^(multiplier n*A) := by
  have b : base n T H ≤ 2^((n+2)*A) := by
    rw [show (n+2)*A = A+(A+A*n) by ring]
    apply inc p
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul hm (Nat.pow_le_pow_left hh n)
  have e : peak n T H ≤ 2^(leafBits n*A) := by
    rw [show leafBits n*A = A + ((A + ((n+2)*A)*2^n) + A) by unfold leafBits; ring]
    apply inc p
    rw [pow_add,pow_add,pow_mul 2 ((n+2)*A)]
    exact Nat.mul_le_mul (Nat.mul_le_mul hn (Nat.pow_le_pow_left b _)) hh
  have h : factor n T H ≤ 2^(A+(A+(leafBits n*A)*n)) := by
    apply inc p
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul ht (Nat.pow_le_pow_left e _)
  refine (Nat.mul_le_mul h e).trans_eq ?_
  rw [← pow_add]
  congr 1
  unfold multiplier
  ring

end V88.Repeat
