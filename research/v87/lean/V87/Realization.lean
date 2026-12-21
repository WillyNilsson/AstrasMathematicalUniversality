import V87.ReesDepth
import V87.Represent
import OAI.NumberTheory.Transcendence.Schanuel.CAT.LimitGeometry

open OAI.NumberTheory.Transcendence.Schanuel.CAT
open CatZeroCone Filter Topology NumberField IsDedekindDomain FiltrationCone Finset
open scoped NNReal RealInnerProductSpace

namespace V87
noncomputable section

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L}
  {x y : X} {A B C : ℝ}


variable (X) (P : HeightOneSpectrum (𝓞 L))

/-- The order of the two limits is the same as in ReesLimit. -/
instance reesFree : UL.Free reesFilter where
  exists_tendsto := by
    refine ⟨Prod.fst, tendsto_atTop.mpr ?_⟩
    intro n
    apply eventually_reesFilter.mpr
    filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop n)] with k h
    exact .of_forall fun _ => h

namespace Rees

abbrev Fibre (i : ℕ × ℕ+) :=
  RealFiltration (((X.lattices P).place.adicQuotient (𝓞 L) i.2).Sub Unit)

instance fibre_space (i : ℕ × ℕ+) : Space (Fibre X P i) := catSpace _

/-- An arithmetic tower of Rees filtrations in the pointed limit
interface of OpenAI. The factor 1/k! is in the metric units here. -/
def view (x : X) (i : ℕ × ℕ+) : Fibre X P i :=
  let q := (i.1.factorial : ℝ≥0)
  q⁻¹ • (X.lattices P).reesFiltration (q • x.out i.1) i.2

abbrev Target := UL reesFilter (view X P 0)

variable {X}

theorem dist_view (x y : X) :
    Tendsto (fun i => dist (view X P x i) (view X P y i)) reesFilter
      (𝓝 (reesDistance P x y)) := by
  refine (reesStage_tendsto P x y).congr fun i => ?_
  unfold view
  rw [dist_smul_smul, NNReal.coe_inv]
  rw [← div_eq_inv_mul]
  rfl

def point (x : X) : Target X P := (UL.Near.of_tendsto (dist_view P x 0)).pt

theorem point_dist (x y : X) : dist (point P x) (point P y) = reesDistance P x y :=
  tendsto_nhds_unique ((UL.Near.of_tendsto (dist_view P x 0)).lim_pt.dist
    (UL.Near.of_tendsto (dist_view P y 0)).lim_pt) (dist_view P x y)

def ray (x : X) : Ray (Target X P) := (compatible_rees P).ray (point_dist P) x

theorem specializes : Specializes (ray (X := X) P) :=
  (compatible_rees P).specializes (point_dist P)

theorem ray_apply (x : X) (s : ℝ≥0) : ray P x s = point P (s • x) := rfl

/-- The reference point is arbitrary in the generic cone. -/
theorem bus (x y : X) : -(ray P x).bus (point P y) = P.pairing.pair x y :=
  (compatible_rees P).represents (point_dist P) x y

theorem pairing (x y : X) :
    (specializes (X := X) P).pairing.pair x y = P.pairing.pair x y :=
  (compatible_rees P).represents_at_one (point_dist P) x y

end Rees
end
end V87
