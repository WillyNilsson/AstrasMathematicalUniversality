import V88.WalshPlane

/-! A signed term may choose its own row permutation. The column
permutation is always the identity. -/
namespace V88.Relabel
open Finset
open scoped Classical
noncomputable section

structure Term (V : Type) where
  row : Equiv.Perm V
  left : V → ℂ
  right : V → ℂ
  left_sq : ∀ x, left x ^ 2 = 1
  right_sq : ∀ x, right x ^ 2 = 1

variable {V F : Type}

def Term.eval (t : Term V) (w : V → V → ℂ) (x y : V) :=
  t.left x * w (t.row x) y * t.right y

variable [AddCommGroup V] [Field F] [CharP F 2]
  (e : V ≃+ F × F)

omit [CharP F 2] in
lemma cross_add (x y z : F × F) : cross x (y+z) = cross x y + cross x z := by
  simp only [cross,Prod.fst_add,Prod.snd_add]
  ring

def rowChar (φ : AddChar F ℂ) (x : V) : AddChar V ℂ :=
  ⟨fun y => φ (cross (e x) (e y)),by simp [cross],
    fun y z => by rw [map_add,cross_add,φ.map_add_eq_mul]⟩

theorem distinct (φ : AddChar F ℂ) (hφ : φ ≠ 0) : Function.Injective (rowChar e φ) := by
  intro x y he
  by_contra hn
  obtain ⟨z,hz⟩ := AddChar.ne_zero_iff.mp hφ
  obtain ⟨p,hp⟩ := onto (e x - e y) (sub_ne_zero.mpr (e.injective.ne hn)) z
  have hh : φ (cross (e x) p) = φ (cross (e y) p) := by
    have hc := congrArg (fun h => h (e.symm p)) he
    simpa [rowChar] using hc
  have ha : cross (e x - e y) p + cross (e y) p = cross (e x) p := by
    simp only [cross,Prod.fst_sub,Prod.snd_sub]
    ring
  rw [hp] at ha
  have h1 : φ z * φ (cross (e y) p) = 1 * φ (cross (e y) p) := by
    rw [← φ.map_add_eq_mul,ha,hh,one_mul]
  have hne : φ (cross (e y) p) ≠ 0 := by
    intro h
    have ht := signs φ (cross (e y) p)
    simp [h] at ht
  exact hz (mul_right_cancel₀ hne h1)

variable [Fintype V] (w : V ≃ AddChar V ℂ)

def reindex (φ : AddChar F ℂ) (hφ : φ ≠ 0) : Equiv.Perm V :=
  (Equiv.ofBijective (rowChar e φ)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨distinct e φ hφ,AddChar.card_eq.symm⟩)).trans w.symm

def correction (c : F) (φ : {φ : AddChar F ℂ // φ ≠ 0}) : Term V where
  row := reindex e w φ.val φ.property
  left := fun x => -φ.val (quad c (e x))
  right := fun y => φ.val (quad c (e y))
  left_sq x := by rw [neg_sq,signs]
  right_sq y := signs _ _

theorem correction_eval (c : F) (φ : {φ : AddChar F ℂ // φ ≠ 0}) (x y : V) :
    (correction e w c φ).eval (fun x y => w x y) x y =
      -φ.val (quad c (e x+e y)) := by
  have hp : w (reindex e w φ.val φ.property x) = rowChar e φ.val x := by
    simp [reindex]
  simp only [Term.eval,correction,hp,neg_mul,polar,AddChar.map_add_eq_mul]
  rfl

end
end V88.Relabel
