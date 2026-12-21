import V88.Shear

/-! A reversible change of coordinates on 1 + 2|J| copies. The extra
copy makes the correction work without dividing by two. -/

namespace V88.Hyperbolic

open Matrix

abbrev Copies (J V : Type*) := V × (J → V) × (J → V)

variable {R J V : Type*} [CommRing R] [Fintype J] [LinearOrder J]
    [AddCommGroup V] [Module R V]

def mid (R : Type*) [CommRing R] [Module R V] (x : Copies J V) :=
  x.2.1 - act (K R J) x.2.2 - (fun _ => x.1)

def convert (A : Matrix J J R) (x : Copies J V) : Copies J V :=
  (x.1 + total x.2.2, mid R x + x.2.2, act A (mid R x))

theorem mid_add (x y : Copies J V) : mid R (x+y) = mid R x + mid R y := by
  simp only [mid, Prod.fst_add, Prod.snd_add, act_add]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply]
  abel

theorem convert_add (A : Matrix J J R) (x y : Copies J V) :
    convert A (x + y) = convert A x + convert A y := by
  simp only [convert, mid_add, Prod.fst_add, Prod.snd_add, total_add, act_add,
    Prod.mk_add_mk]
  rw [add_add_add_comm x.1 y.1, add_add_add_comm (mid R x) (mid R y)]

theorem injective (A : Matrix J J R) (h : Aᵀ * A = -1) :
    Function.Injective (convert A (V := V)) := by
  intro x y he
  have hw : mid R x = mid R y := by
    have H := congrArg (fun t : Copies J V => act Aᵀ t.2.2) he
    simpa [convert, reverse_act A h] using H
  have hv : x.2.2 = y.2.2 := by
    have H := congrArg (fun t : Copies J V => t.2.1) he
    simpa [convert, hw] using H
  have hz : x.1 = y.1 := by
    simpa [convert, hv] using congrArg Prod.fst he
  have hu : x.2.1 = y.2.1 := by
    simpa [mid, hz, hv] using hw
  exact Prod.ext hz (Prod.ext hu hv)

theorem reversible [Finite V] (A : Matrix J J R) (h : Aᵀ * A = -1) :
    Function.Bijective (convert A (V := V)) :=
  ⟨injective A h, Finite.surjective_of_injective (injective A h)⟩

end V88.Hyperbolic
