import V88.WalshWord
import V88.WalshSum

/-! The sign coefficient tensor at 2r bits per wire produces the
two independent wires exactly with 2^(r+1)-1 signed terms. -/
namespace V88.Relabel
open Finset
open scoped Classical
noncomputable section

variable {r : ℕ}

theorem size_words (r : ℕ) : Fintype.card (Words r) = 2^r * 2^r := by
  simp only [Words,Pair,Bit,Fintype.card_fun,Fintype.card_prod,ZMod.card,Fintype.card_fin,
    mul_pow]

theorem identify (F : Type) [Field F] [Algebra Bit F] [Fintype F]
    (hc : Fintype.card F = 2^r) :
    Nonempty (Words r ≃+ F × F) := by
  have he : Fintype.card (Words r) = Fintype.card (F × F) := by
    rw [size_words,Fintype.card_prod,hc]
  rw [Module.card_eq_pow_finrank (K := Bit) (V := Words r),
    Module.card_eq_pow_finrank (K := Bit) (V := F × F), ZMod.card] at he
  exact ⟨(LinearEquiv.ofFinrankEq (R := Bit) (Words r) (F × F)
    (Nat.pow_right_injective (by decide : 2 ≤ 2) he)).toAddEquiv⟩

abbrev Flags (F : Type) [Field F] (r : ℕ) :=
  (Fin r → Bool) ⊕ {φ : AddChar F ℂ // φ ≠ 0}

theorem via_field (F : Type) [Field F] [Algebra Bit F] [Fintype F] [CharP F 2]
    (hc : Fintype.card F = 2^r) :
    ∃ t : Fin (2^(r+1)-1) → Term (Words r),
      ∀ x y, (∑ i, (t i).eval walsh x y) = 1 := by
  obtain ⟨e⟩ := identify F hc
  obtain ⟨c,hc'⟩ := choose_c F
  have hflags : Fintype.card (Fin (2^(r+1)-1)) = Fintype.card (Flags F r) := by
    rw [Fintype.card_fin,Fintype.card_sum,char_count,hc,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_bool,pow_succ]
    have h : 0 < (2:ℕ)^r := pow_pos (by decide) _
    omega
  let a := Fintype.equivOfCardEq hflags
  let f : Flags F r → Term (Words r) := Sum.elim shears (correction e (table r) c)
  refine ⟨fun i => f (a i),fun x y => ?_⟩
  rw [Equiv.sum_comp a (fun i => (f i).eval walsh x y),Fintype.sum_sum_type]
  change (∑ t, (shears t).eval walsh x y) +
    (∑ φ, (correction e (table r) c φ).eval (fun x y => table r x y) x y) = 1
  rw [large,corrections e (table r) c hc',hc,Nat.cast_pow,Nat.cast_ofNat,add_sub_cancel]

theorem signed_sum (hr : r ≠ 0) :
    ∃ t : Fin (2^(r+1)-1) → Term (Words r),
      ∀ x y, (∑ i, (t i).eval walsh x y) = 1 := by
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite _
  exact via_field (GaloisField 2 r) (by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 r hr)

end
end V88.Relabel
