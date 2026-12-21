module

public import Astra.Partition
public import Astra.CarryPrice
public import Astra.RepeatBound
public import Astra.SharpCases

/-!
# Limits on the size of an exact-two partition

The natural scale for comparing the number of colors with the ball
volume differs from that for one exact covering. In particular the
ten-percent requirement with this normalization fails at length 47.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Astra.SmallCover Astra.Preparata
open scoped Classical
noncomputable section

variable {n m d : ℕ} {Y : Type} [Fintype Y]

theorem TwoColors.cap (col : TwoColors n Y) : Fintype.card Y ≤ volume (n-2) 2 := by
  obtain ⟨C,cov,h⟩ := col.small
  obtain ⟨y,hy,dist⟩ := cov 0
  have two : 2 ≤ n := dist.ge.trans ((card_le_univ (difference y 0)).trans_eq (Fintype.card_fin n))
  have p := h.trans (exactTwoVolumeFloor cov two)
  rw [mul_comm _ C.card] at p
  exact Nat.le_of_mul_le_mul_left p (card_pos.mpr ⟨_,hy⟩)

theorem TwoColors.repeatedCap (col : TwoColors n Y) (large : 3 ≤ n) (mod3 : n%3=2) :
    (4*n-5)*Fintype.card Y ≤ (4*n-9)*volume (n-2) 2+2*(n.choose 2+1) := by
  obtain ⟨C,cov,h⟩ := col.small
  have p : 0 < C.card := by
    obtain ⟨y,hy,_⟩ := cov 0
    exact card_pos.mpr ⟨y,hy⟩
  apply Nat.le_of_mul_le_mul_left _ p
  linarith only [Nat.mul_le_mul_left (4*n-5) h,exactTwoRepeated cov large mod3]

theorem shortPartition (a : Array ℕ) (d : ℕ)
    (test : ∀ z : Fin (2^d), ∃ i j : Fin a.size, i ≠ j ∧
      ((a[i.val]?.getD 0) ^^^ (a[j.val]?.getD 0))=z.val)
    (eq : 2^d=volume (a.size-2) 2) :
    ∃ (Y : Type) (_ : Fintype Y), TwoColors a.size Y ∧ Fintype.card Y = volume (a.size-2) 2 := by
  refine ⟨Word d,inferInstance,columnColors (binaryColumns d a) ?_,(wordCard d).trans eq⟩
  intro x
  obtain ⟨z,rfl⟩ := onto d x
  obtain ⟨i,j,ne,e⟩ := test z
  exact ⟨i,j,ne,by simpa only [binaryColumns,unpack] using congrArg (bits d) e⟩

theorem partitionCapEquality (n : ℕ) :
    (∃ (Y : Type) (_ : Fintype Y), TwoColors n Y ∧ Fintype.card Y = volume (n-2) 2) ↔
      n=2 ∨ n=3 ∨ n=4 ∨ n=7 := by
  constructor
  · rintro ⟨Y,_,col,eq⟩
    obtain ⟨C,cov,h⟩ := col.small
    obtain ⟨y,_,d⟩ := cov 0
    have two : 2 ≤ n := d.ge.trans ((card_le_univ (difference y 0)).trans_eq (Fintype.card_fin n))
    rw [eq,mul_comm] at h
    exact (exactTwoEquality n).mp ⟨C,cov,le_antisymm h (exactTwoVolumeFloor cov two)⟩
  · rintro (rfl|rfl|rfl|rfl)
    · exact shortPartition #[0,0] 0 (by decide +kernel) (by decide +kernel)
    · exact shortPartition #[0,0,1] 1 (by decide +kernel) (by decide +kernel)
    · exact shortPartition #[0,0,1,2] 2 (by decide +kernel) (by decide +kernel)
    · exact shortPartition #[0,0,1,2,4,8,15] 4 (by decide +kernel) (by decide +kernel)

theorem TwoColors.ballFloor (col : TwoColors n Y) (large : 2 ≤ n) :
    (n+4)*Fintype.card Y ≤ n*volume n 2 := by
  have c := col.cap
  have e := twoVolume large
  have f : n-2+2=n := Nat.sub_add_cancel large
  linarith only [Nat.mul_le_mul_left (n+4) c,congrArg (fun x => n*x) e,
    congrArg (fun x => n*x) f,congrArg (fun x => n*x) (sphereDouble n),
    congrArg (fun x => n*x) (ballDouble n),sphereDouble n,e,f,large]

theorem TwoColors.nineHalves (col : TwoColors n Y) (large : 6 ≤ n) (mod3 : n%3=2) :
    (2*n+9)*Fintype.card Y ≤ 2*n*volume n 2 := by
  have h := col.repeatedCap (by omega) mod3
  have f : 4*n-5+5=4*n := Nat.sub_add_cancel (by omega)
  have g : 4*n-9+9=4*n := Nat.sub_add_cancel (by omega)
  have e := twoVolume (show 2 ≤ n by omega)
  have u : n-2+2=n := Nat.sub_add_cancel (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*n-5 by omega)
  have bound : (2*n+9)*((4*n-9)*volume (n-2) 2+2*(n.choose 2+1)) ≤
      (4*n-5)*(2*n*volume n 2) := by
    have x : 2*volume (n-2) 2+3*n=n*n+4 := by linarith only [sphereDouble n,e,u]
    have y : 2*volume n 2=n*n+n+2 := by linarith only [ballDouble n]
    have z := sphereDouble n
    zify at f g x y z large ⊢
    rw [show (↑(4*n-5:ℕ):ℤ)=4*n-5 by linarith,show (↑(4*n-9:ℕ):ℤ)=4*n-9 by linarith]
    nlinarith only [large,congrArg (fun v => (2*(n:ℤ)+9)*(4*n-9)*v) x,
      congrArg (fun v => (4*(n:ℤ)-5)*(2*n)*v) y,congrArg (fun v => (2*(n:ℤ)+9)*v) z,
      mul_nonneg (show (0:ℤ) ≤ n-6 by omega) (show (0:ℤ) ≤ n+6 by omega)]
  linarith only [Nat.mul_le_mul_left (2*n+9) h,bound]

theorem partition47 (col : TwoColors 47 Y) : Fintype.card Y ≤ 1025 := by
  have h := col.repeatedCap (by decide) (by decide)
  rw [show volume (47-2) 2=1036 by decide +kernel,
    show Nat.choose 47 2=1081 by decide +kernel] at h
  omega

theorem noEarlyPartition48 (N : ℕ) (h : ∀ n ≥ N, TenPartition n) : 48 ≤ N := by
  by_contra! e
  obtain ⟨Y,_,col,price⟩ := h 47 (by omega)
  rw [show volume 47 2=1129 by decide +kernel] at price
  have := partition47 col
  omega

end
end Astra.Hamming
