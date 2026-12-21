import V88.Visible
import V88.Constants
import V88.Six

/-!
Arbitrary coefficients on the original reports. Compare two lifts of
one constant price on the actual AAC layout. No translated copy.
-/

open Tensor TensorClass Partitions NumberField Gaussian Gaussian.Layout
open V87 Coupled

noncomputable section

namespace V88.Value

variable {A K L Ω : Type} [CommRing A] [ValuedSeminormedRing K]
    [ValuedSeminormedRing L] [Fintype Ω]

theorem read_le (a : A →+* K) (b : A →+* L)
    (F : GeodesicFunctional K) (G : GeodesicFunctional L)
    (old : ∀ t, F (TensorClass.map a t) ≤ G (TensorClass.map b t))
    (M : Layout Ω) (p : Plane) (readable : ∀ s t, M.partitionAt p s t → s = t)
    (f : Ω → K) (g : Ω → L) (small : ∀ s, abv K (f s) ≤ abv L (g s)) :
    M.size F f ≤ M.size G g := by
  classical
  refine ciSup_le fun P => ?_
  let Q : Finset Plane := insert p P
  let i : Q := ⟨p, by simp [Q]⟩
  let : Nonempty Q := ⟨i⟩
  let κ : Partitions Q Ω := fun q => M.partitionAt q
  refine (apply_tensorOn_mono F (Q := Q) (fun q h _ => Finset.mem_insert_of_mem h)).trans
    (le_trans ?_ (apply_tensorOn_le_size G Q))
  have see (j : Unit) (s t : Ω) (h : κ i s t) : f s = f t ∧ g s = g t := by
    rw [readable s t h]
    exact ⟨rfl,rfl⟩
  have cmp := visible_le a b F.toFunctional G.toFunctional old (Subtype.val : Q → Plane) κ
    (1 : Ω → A) (fun _ : Unit => i) (fun _ : Unit => f) (fun _ : Unit => g) see
    (fun s => by simpa using small s)
  simpa using! cmp

theorem read_eq (a : A →+* K) (b : A →+* L)
    (F : GeodesicFunctional K) (G : GeodesicFunctional L)
    (old : ∀ t, F (TensorClass.map a t) = G (TensorClass.map b t))
    (M : Layout Ω) (p : Plane) (readable : ∀ s t, M.partitionAt p s t → s = t)
    (f : Ω → K) (g : Ω → L) (same : ∀ s, abv K (f s) = abv L (g s)) :
    M.size F f = M.size G g :=
  (read_le a b F G (fun t => (old t).le) M p readable f g fun s => (same s).le).antisymm
    (read_le b a G F (fun t => (old t).ge) M p readable g f fun s => (same s).ge)

variable {E : Type} [Field E] [NumberField E] {σ : ValuedPoint (𝓞 E)}
    {F : GeodesicFunctional (𝓞 E)} (G H : F.LocalFunctional σ)

theorem reports {X Y : Type}
    (old : ∀ t : TensorClass (𝓞 E) Plane,
      G.toFunctional (TensorClass.map (algebraMap (𝓞 E) σ.Ω) t) =
        H.toFunctional (TensorClass.map (algebraMap (𝓞 E) σ.Ω) t))
    (x y : Plane) (l : Ω → X) (r : Ω → Y)
    (f g : Ω → σ.Ω) (same : ∀ s, abv σ.Ω (f s) = abv σ.Ω (g s)) :
    (Relay.originalAAC x y l r).size G.functional f =
      (Relay.originalAAC x y l r).size H.functional g :=
  read_eq (algebraMap (𝓞 E) σ.Ω) (algebraMap (𝓞 E) σ.Ω)
    G.functional H.functional old (Relay.originalAAC x y l r) 0
    (fun _ _ h => h.1.1 (by simp)) f g same

theorem six (old : ∀ t : TensorClass (𝓞 E) Plane,
      G.toFunctional (TensorClass.map (algebraMap (𝓞 E) σ.Ω) t) =
        H.toFunctional (TensorClass.map (algebraMap (𝓞 E) σ.Ω) t))
    (x y : Plane) (f g : Slots → σ.Ω)
    (same : ∀ s, abv σ.Ω (f s) = abv σ.Ω (g s)) :
    (Relay.originalAAC x y (fun s => (left s).1) (fun s => (right s).1)).size G.functional f =
      (Relay.originalAAC x y (fun s => (left s).1) (fun s => (right s).1)).size H.functional g :=
  reports G H old _ _ _ _ f g same

end V88.Value
