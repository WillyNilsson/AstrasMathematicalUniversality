module

public import Astra.LocalRead

/-!
# Local interpolation suffices for the subspace identities
-/
@[expose] public section

namespace Astra.Hamming.LocalPlanes
open Finset Green40Record Green40Record.RFSpread
open scoped Classical
noncomputable section

variable {m r d c n : ℕ} {Y K L E : Type} [Field K] [Field L]

section Counting

variable [AddCommGroup Y]

def rows (r : ℕ) (u : Fin m → Y) (i : Fin m) :=
  (univ.powersetCard (r-1)).image (fun S => u i + ∑ j ∈ S, u j)

def around (u : Fin m → Y) (f : Fin r ↪ Fin m) :=
  univ.biUnion (fun a => rows r u (f a))

theorem aroundSize (u : Fin m → Y) (f : Fin r ↪ Fin m) :
    (around u f).card ≤ r*m^(r-1) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ : Fin r, m^(r-1) := by
      apply sum_le_sum
      intro i _
      unfold rows
      exact card_image_le.trans (by
        rw [card_powersetCard,card_univ,Fintype.card_fin]
        exact Nat.choose_le_pow _ _)
    _ = _ := by simp

theorem nearRow {u : Fin m → Y} {a b : Fin r} {f g : Fin r ↪ Fin m}
    (eq : f a = g b) : ∑ i, u (g i) ∈ around u f := by
  apply mem_biUnion.mpr
  refine ⟨a,mem_univ _,mem_image.mpr ⟨(univ.erase b).map g,?_,?_⟩⟩
  · exact mem_powersetCard.mpr ⟨subset_univ _,by simp [card_erase_of_mem]⟩
  rw [eq,sum_map]
  exact add_sum_erase _ (fun i => u (g i)) (mem_univ _)

end Counting

variable [Algebra K L] [Fintype Y] {ι : Y ↪ L} {θ : L →ₗ[K] K}

abbrev slice (ι : Y ↪ L) (θ : L →ₗ[K] K) (r c d : ℕ) (y : Y) (v : K) :=
  (cut 0 r y v).comap (project ι θ r c d)

abbrev piece (ι : Y ↪ L) (θ : L →ₗ[K] K) (c d : ℕ)
    (head : E → Y) (slope : E → K) (s : E → Fin r ↪ Fin m) (i : Fin m) :=
  (U 0 head slope s i).comap (project ι θ r c d)

variable {head : E → Y} {slope : E → K} {s : E → Fin r ↪ Fin m}

def readRows (S : Finset Y) :
    Ambient 0 K Y r →ₗ[K] (S → K × K) where
  toFun x := fun i => x.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem localSpan (rp : 1 ≤ r) (pres : Prescribes ι θ r c d)
    (inj : ∀ e f, head e = head f → slope e = slope f → e = f)
    (sep : ∀ e f, head e = head f → ∀ a b, s e a = s f b → e = f)
    (uniq : ∀ e f, (∀ a, ∃ b, s e a = s f b) → e = f) (e : E)
    (S : Finset Y) (small : S.card ≤ d)
    (all : ∀ f a b, s f b = s e a → head f ∈ S) :
    (⨆ a, piece ι θ c d head slope s (s e a)) = slice ι θ r c d (head e) (slope e) := by
  let T := piece ι θ c d head slope s
  let X := ⨆ a, T (s e a)
  let A := project ι θ r c d
  let R := readRows (K:=K) (r:=r) S
  have move (a : Fin r) (x : Ambient 0 K Y r) (z : Space K L r c d)
      (hx : x ∈ U 0 head slope s (s e a)) (eq : R x = R (A z)) : z ∈ T (s e a) := by
    change A z ∈ U 0 head slope s (s e a)
    apply (mem_U 0).mpr
    intro f b h
    have same : x.1 (head f) = (A z).1 (head f) := congrFun eq ⟨head f,all f a b h⟩
    rw [mem_cut,←same]
    exact (mem_cut 0).mp ((mem_U 0).mp hx f b h)
  have incl : (cut 0 r (head e) (slope e)).map R ≤ X.map (R.comp A) := by
    rw [←span_U 0 rp inj sep uniq e,Submodule.map_iSup]
    apply iSup_le
    intro a z hz
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz
    obtain ⟨v,hv⟩ := pres S small x.1
    have eq : R x = R (A v) := funext (fun i => (hv i i.property).symm)
    exact Submodule.mem_map.mpr ⟨v,Submodule.mem_iSup_of_mem a (move a x v hx eq),eq.symm⟩
  apply le_antisymm
  · exact iSup_le fun a _ h => (mem_U 0).mp h e a rfl
  intro z hz
  obtain ⟨x,hx,eq⟩ := Submodule.mem_map.mp
    (incl (Submodule.mem_map.mpr ⟨A z,hz,rfl⟩))
  let a : Fin r := ⟨0,rp⟩
  have dif : z-x ∈ X := by
    apply Submodule.mem_iSup_of_mem a
    apply move a 0 _ (Submodule.zero_mem _)
    change R (A x) = R (A z) at eq
    rw [map_zero,map_sub,map_sub,eq,sub_self]
  exact (sub_add_cancel z x) ▸ X.add_mem dif hx

theorem span [AddCommGroup Y] (rp : 1 ≤ r) (pres : Prescribes ι θ r c d)
    (u : Fin m → Y) (sum : ∀ f, ∑ i, u (s f i) = head f)
    (room : r*m^(r-1) ≤ d)
    (inj : ∀ e f, head e = head f → slope e = slope f → e = f)
    (sep : ∀ e f, head e = head f → ∀ a b, s e a = s f b → e = f)
    (uniq : ∀ e f, (∀ a, ∃ b, s e a = s f b) → e = f) (e : E) :
    (⨆ a, piece ι θ c d head slope s (s e a)) = slice ι θ r c d (head e) (slope e) := by
  apply localSpan rp pres inj sep uniq e _ ((aroundSize u (s e)).trans room)
  intro f a b h
  rw [←sum f]
  exact nearRow h.symm

end
end Astra.Hamming.LocalPlanes
