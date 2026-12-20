/-
Adapted from Guillaume Baud (@Norm90732), Green40.green_40.f_eq_one_for_all.lean.
Apache-2.0. See LICENSE-Baud and NOTICE.md for source and modifications.
-/
module

public import Astra.Rank

@[expose] public section

namespace Astra

namespace Green40Record.RFSpread
open Finset
open scoped Classical
noncomputable section
variable (l : ℕ)

abbrev Ambient (K Y : Type) [Fintype Y] (j : ℕ) :=
  (Y → K × K) × (Fin ((j-1)*(2*Fintype.card Y+l)+1+l) → K)

variable {K Y E I : Type} [Field K] [Fintype Y] {j : ℕ}

def eval (K : Type) [Field K] (j : ℕ) (y : Y) : Ambient l K Y j →ₗ[K] K × K where
  toFun z := z.1 y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def defect (j : ℕ) (y : Y) (m : K) : Ambient l K Y j →ₗ[K] K where
  toFun z := (z.1 y).2 - m*(z.1 y).1
  map_add' a b := by simp; ring
  map_smul' a b := by simp; ring

def cut (j : ℕ) (y : Y) (m : K) := LinearMap.ker (defect l j y m)

def U (head : E → Y) (slope : E → K) (s : E → Fin j ↪ I) (i : I) :
    Submodule K (Ambient l K Y j) :=
  ⨅ e : E, ⨅ a : Fin j, ⨅ _ : s e a = i, cut l j (head e) (slope e)

theorem mem_cut {y : Y} {m : K} {z : Ambient l K Y j} :
    z ∈ cut l j y m ↔ (z.1 y).2 = m*(z.1 y).1 := by
  rw [cut,LinearMap.mem_ker]
  exact sub_eq_zero

theorem mem_U {head : E → Y} {slope : E → K} {s : E → Fin j ↪ I} {i : I}
    {z : Ambient l K Y j} :
    z ∈ U l head slope s i ↔ ∀ e a, s e a = i → z ∈ cut l j (head e) (slope e) := by
  simp only [U,Submodule.mem_iInf]

variable [Fintype K]

def mark (j : ℕ) (y : Y) (m : K) :=
  univ.filter fun z : Ambient l K Y j => z ∈ cut l j y m ∧ (z.1 y).1 ≠ 0

theorem mem_mark {y : Y} {m : K} {z : Ambient l K Y j} :
    z ∈ mark l j y m ↔ z ∈ cut l j y m ∧ (z.1 y).1 ≠ 0 := by simp [mark]

theorem disjoint_mark (j : ℕ) (y : Y) {m n : K} (ne : m ≠ n) :
    Disjoint (mark l j y m) (mark l j y n) := by
  refine disjoint_left.mpr fun z h g => ne ?_
  obtain ⟨a,nz⟩ := (mem_mark l).mp h
  exact mul_right_cancel₀ nz (((mem_cut l).mp a).symm.trans ((mem_cut l).mp ((mem_mark l).mp g).1))

theorem card_ambient (K Y : Type) [Field K] [Fintype K] [Fintype Y] (jp : 1 ≤ j) :
    Fintype.card (Ambient l K Y j) = Fintype.card K ^ (j*(2*Fintype.card Y+l)+1) := by
  simp only [Ambient,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,←pow_two,←pow_mul,
    ←pow_add]
  congr 1
  calc
    _ = (1 + (j-1))*(2*Fintype.card Y+l)+1 := by ring
    _ = _ := by rw [show 1+(j-1)=j by omega]

omit [Fintype K] in
theorem card_ker {H D : Type} [AddCommGroup H] [Module K H] [Fintype H]
    [AddCommGroup D] [Module K D] [Fintype D] (f : H →ₗ[K] D)
    (surj : Function.Surjective f) :
    Fintype.card (LinearMap.ker f) * Fintype.card D = Fintype.card H := by
  have h := (LinearMap.ker f).card_eq_card_quotient_mul_card
  rw [Nat.card_congr (f.quotKerEquivOfSurjective surj).toEquiv] at h
  simpa only [Nat.card_eq_fintype_card] using h.symm

theorem card_cut (jp : 1 ≤ j) (y : Y) (m : K) :
    Fintype.card (cut l j y m) = Fintype.card K ^ (j*(2*Fintype.card Y+l)) := by
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α:=K))
  rw [←pow_succ,←card_ambient l K Y jp]
  apply card_ker (defect l j y m)
  intro z
  exact ⟨(fun _ => (0,z),0),by simp [defect]⟩

theorem card_mark (jp : 1 ≤ j) (y : Y) (m : K) :
    (mark l j y m).card = (Fintype.card K-1)*Fintype.card K^(j*(2*Fintype.card Y+l)-1) := by
  let d := j*(2*Fintype.card Y+l)
  have pos : 0 < d := Nat.mul_pos jp (show 0 < 2 * Fintype.card Y + l by
    have := Fintype.card_pos_iff.mpr (show Nonempty Y from ⟨y⟩); positivity)
  have eq : d-1+1 = d := by omega
  let Z := LinearMap.ker (eval l K j y)
  have zcard : Fintype.card Z = Fintype.card K^(d-1) := by
    apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α:=K × K))
    rw [card_ker (eval l K j y) (by intro v; exact ⟨(fun _ => v,0),rfl⟩),
      card_ambient l K Y jp,Fintype.card_prod,←mul_assoc (Fintype.card K^(d-1)),←pow_succ,eq,←pow_succ]
  have decomp : (mark l j y m).card + Fintype.card Z = Fintype.card (cut l j y m) := by
    let T := univ.filter fun z : Ambient l K Y j => z ∈ cut l j y m
    have split := card_filter_add_card_filter_not (s:=T) (fun z => (z.1 y).1 ≠ 0)
    have first : T.filter (fun z => (z.1 y).1 ≠ 0) = mark l j y m := by
      ext z
      simp [T,mark]
    have rest : T.filter (fun z => ¬(z.1 y).1 ≠ 0) =
        univ.filter (fun z : Ambient l K Y j => z ∈ Z) := by
      ext z
      simp only [T,Z,mem_filter,mem_univ,true_and,not_not,mem_cut,LinearMap.mem_ker]
      change _ ↔ z.1 y = 0
      rw [Prod.ext_iff]
      simp only [Prod.fst_zero,Prod.snd_zero]
      constructor
      · rintro ⟨a,b⟩; exact ⟨b,by rw [a,b,mul_zero]⟩
      · rintro ⟨a,b⟩; exact ⟨by rw [a,b,mul_zero],a⟩
    rw [first,rest] at split
    simpa only [T,Fintype.card_subtype] using split
  rw [zcard,card_cut l jp,show j*(2*Fintype.card Y+l) = d from rfl] at decomp
  rw [Nat.sub_mul,one_mul,mul_comm (Fintype.card K),←pow_succ,eq]
  exact Nat.eq_sub_of_add_eq decomp

theorem card_U (head : E → Y) (slope : E → K) (s : E → Fin j ↪ I) (i : I) :
    Fintype.card K ^ ((j-1)*(2*Fintype.card Y+l)+1) ≤ Fintype.card (U l head slope s i) := by
  let f : (Fin ((j-1)*(2*Fintype.card Y+l)+1+l) → K) → U l head slope s i :=
    fun z => ⟨(0,z),(mem_U l).mpr fun _ _ _ => (mem_cut l).mpr (by simp)⟩
  have inj : Function.Injective f := fun _ _ h => congrArg (fun v => v.val.2) h
  have hh := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fun,Fintype.card_fin] at hh
  exact le_trans (Nat.pow_le_pow_right (Fintype.card_pos (α:=K)) (Nat.le_add_right _ _)) hh

end
end Green40Record.RFSpread

/- Unrestricted sums on each designated support span its entire cut.
At a different head a position is either free, or the support meets
two different slopes. Two distinct lines span a plane. -/
namespace Green40Record.RFSpread
open Finset
open scoped Classical
noncomputable section
variable (l : ℕ)

variable {K Y E I : Type} [Field K] [Fintype Y] {j : ℕ}
  {head : E → Y} {slope : E → K} {s : E → Fin j ↪ I}

def point (j : ℕ) (y : Y) (v : K × K) : Ambient l K Y j :=
  (fun x => if x = y then v else 0,0)

theorem point_add (j : ℕ) (y : Y) (v w : K × K) :
    point l j y v + point l j y w = point l j y (v+w) := by
  apply Prod.ext
  · funext x; by_cases h : x = y <;> simp [point,h]
  · simp [point]

theorem point_sum (z : Ambient l K Y j) :
    (∑ y, point l j y (z.1 y)) + (0,z.2) = z := by
  apply Prod.ext
  · funext x; simp [Prod.fst_sum,Finset.sum_apply,point]
  · simp [Prod.snd_sum,point]

theorem split_lines {m n : K} (ne : m ≠ n) (z : K × K) :
    ∃ v w : K × K, v.2 = m*v.1 ∧ w.2 = n*w.1 ∧ v+w=z := by
  let a := (z.2 - n*z.1)/(m-n)
  refine ⟨(a,m*a),(z.1-a,n*(z.1-a)),rfl,rfl,Prod.ext ?_ ?_⟩
  · exact add_sub_cancel _ _
  · change m*a+n*(z.1-a) = z.2
    have h : (m-n)*a = z.2 - n*z.1 := mul_div_cancel₀ _ (sub_ne_zero.mpr ne)
    linear_combination h

theorem point_mem {i : I} {y : Y} {v : K × K}
    (constraint : ∀ f b, head f = y → s f b = i → v.2 = slope f*v.1) :
    point l j y v ∈ U l head slope s i := by
  apply (mem_U l).mpr
  intro f b h
  apply (mem_cut l).mpr
  by_cases eq : head f = y
  · simpa only [point,ite_eq_left eq] using constraint f b eq h
  · simp [point,eq]

theorem point_free (e : E) (a : Fin j) (y : Y)
    (free : ¬∃ f b, head f = y ∧ s f b = s e a) (v : K × K) :
    point l j y v ∈ ⨆ a : Fin j, U l head slope s (s e a) := by
  apply (le_iSup (fun a => U l head slope s (s e a)) a : U l head slope s (s e a) ≤ _)
  exact point_mem l (fun f b he hi => (free ⟨f,b,he,hi⟩).elim)

theorem point_line (sep : ∀ e f, head e = head f → ∀ a b, s e a = s f b → e = f)
    (e f : E) (a b : Fin j) (y : Y) (eq : head f = y) (hit : s f b = s e a)
    {v : K × K} (onLine : v.2 = slope f*v.1) :
    point l j y v ∈ ⨆ a : Fin j, U l head slope s (s e a) := by
  apply (le_iSup (fun a => U l head slope s (s e a)) a : U l head slope s (s e a) ≤ _)
  apply point_mem l
  intro g c hg h
  rwa [sep g f (hg.trans eq.symm) c b (h.trans hit.symm)]

theorem span_point (jp : 1 ≤ j) (inj : ∀ e f, head e = head f → slope e = slope f → e = f)
    (sep : ∀ e f, head e = head f → ∀ a b, s e a = s f b → e = f)
    (uniq : ∀ e f, (∀ a, ∃ b, s e a = s f b) → e = f) (e : E) (y : Y)
    (z : Ambient l K Y j) (hz : z ∈ cut l j (head e) (slope e)) :
    point l j y (z.1 y) ∈ ⨆ a : Fin j, U l head slope s (s e a) := by
  let a : Fin j := ⟨0,jp⟩
  by_cases he : head e = y
  · exact point_line l sep e e a a y he rfl (he ▸ (mem_cut l).mp hz)
  by_cases free : ∃ a : Fin j, ¬∃ f b, head f = y ∧ s f b = s e a
  · obtain ⟨a',h⟩ := free
    exact point_free l e a' y h _
  have each : ∀ a : Fin j, ∃ f b, head f = y ∧ s f b = s e a :=
    fun a => by_contra fun h => free ⟨a,h⟩
  obtain ⟨f,b,hf,hit⟩ := each a
  have drop : ∃ c, ¬∃ b, s e c = s f b := by
    by_contra! all
    exact he ((congrArg head (uniq e f all)).trans hf)
  obtain ⟨c,miss⟩ := drop
  obtain ⟨g,d,hg,other⟩ := each c
  have diff : slope f ≠ slope g := by
    intro same
    have eq := inj f g (hf.trans hg.symm) same
    exact miss ⟨d,by rwa [eq,eq_comm]⟩
  obtain ⟨v,w,onF,onG,split⟩ := split_lines diff (z.1 y)
  rw [←split,←point_add]
  exact Submodule.add_mem _ (point_line l sep e f a b y hf hit onF)
    (point_line l sep e g c d y hg other onG)

theorem span_U (jp : 1 ≤ j) (inj : ∀ e f, head e = head f → slope e = slope f → e = f)
    (sep : ∀ e f, head e = head f → ∀ a b, s e a = s f b → e = f)
    (uniq : ∀ e f, (∀ a, ∃ b, s e a = s f b) → e = f) (e : E) :
    (⨆ a : Fin j, U l head slope s (s e a)) = cut l j (head e) (slope e) := by
  apply le_antisymm
  · exact iSup_le fun a _ h => (mem_U l).mp h e a rfl
  intro z hz
  rw [←point_sum l z]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun y _ =>
    span_point l jp inj sep uniq e y z hz) ?_
  let a : Fin j := ⟨0,jp⟩
  apply (le_iSup (fun a => U l head slope s (s e a)) a : U l head slope s (s e a) ≤ _)
  exact (mem_U l).mpr (fun _ _ _ => (mem_cut l).mpr (by simp))

end
end Green40Record.RFSpread

/- Counting disjoint marked parts of the successful hyperplanes. -/
namespace Green40Record.RFSpread
open Finset
open scoped Classical
noncomputable section
variable (l : ℕ)
variable {d j n q Q G R W B : ℕ}

theorem mark_error {D E F S L : ℕ}
    (big : 3*n+1 ≤ q) (dp : 0 < D)
    (room : B ≤ Q) (few : n*B ≤ Q) (edges : E = (Q-B)*q) (count : S+F = E)
    (fail : (q-1)*F ≤ 2*E) (hit : L+S*((q-1)*q^(D-1)) ≤ Q*q^(D+1)) :
    n*L ≤ 2*(Q*q^(D+1)) := by
  have le : E ≤ Q*q := edges.trans_le (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have miss : n*(E+(q-1)*F) ≤ Q*q^2 := by
    calc
      _ ≤ n*(E+2*E) := Nat.mul_le_mul_left _ (by omega)
      _ = 3*n*E := by ring
      _ ≤ q*(Q*q) := Nat.mul_le_mul (by omega) le
      _ = _ := by ring
  have eq : S*(q-1)+(E+(q-1)*F)+B*q^2 = Q*q^2 := by
    have a : E+B*q=Q*q := by rw [edges,←add_mul,Nat.sub_add_cancel room]
    calc
      _ = (S+F)*(q-1)+E+B*q^2 := by ring
      _ = E*((q-1)+1)+B*q^2 := by rw [count,mul_add,mul_one]
      _ = (E+B*q)*q := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)];ring
      _ = _ := by rw [a];ring
  have bound : n*(E+(q-1)*F+B*q^2) ≤ 2*(Q*q^2) := by
    rw [mul_add n _ (B*q^2),←mul_assoc n B,two_mul]
    exact Nat.add_le_add miss (Nat.mul_le_mul_right _ few)
  have split : Q*q^(D+1)=Q*q^2*q^(D-1) := by
    rw [mul_assoc,←pow_add,show 2+(D-1)=D+1 by omega]
  rw [split,←eq,add_mul,add_mul,←mul_assoc S] at hit
  rw [split,←mul_assoc 2]
  apply (Nat.mul_le_mul_left n (show L ≤ (E+(q-1)*F+B*q^2)*q^(D-1) by
    rw [add_mul (E+_)];omega)).trans
  rw [←mul_assoc]
  exact Nat.mul_le_mul_right _ bound

variable {Y K E : Type} [Field K] [Fintype K] [Fintype Y]

def part (j : ℕ) (y : Y) (m : K) : Finset (Y × Ambient l K Y j) :=
  (mark l j y m).image (fun z => (y,z))

theorem mark_count (jp : 1 ≤ j) (head : E → Y) (slope : E → K)
    (inj : ∀ e f, head e = head f → slope e = slope f → e = f)
    (S : Finset E) (A : Finset (Y × Ambient l K Y j))
    (hit : ∀ e ∈ S, ∀ z ∈ mark l j (head e) (slope e), (head e,z) ∈ A) :
    Aᶜ.card+S.card*((Fintype.card K-1)*Fintype.card K^(j*(2*Fintype.card Y+l)-1)) ≤
      Fintype.card Y*Fintype.card K^(j*(2*Fintype.card Y+l)+1) := by
  let p := fun e => part l j (head e) (slope e)
  have dis : (S : Set E).PairwiseDisjoint p := by
    intro e _ f _ ne
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,h⟩ := mem_image.mp hy
    obtain ⟨hh,eq⟩ := Prod.mk.inj h
    rw [eq,hh] at hb
    exact disjoint_left.mp (disjoint_mark l j _ (show slope e ≠ slope f from
      fun h => ne (inj _ _ hh.symm h))) ha hb
  have sub : S.biUnion p ⊆ A := by
    intro x hx
    obtain ⟨e,he,h⟩ := mem_biUnion.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact hit _ he _ hz
  have cards (e) : (p e).card =
      (Fintype.card K-1)*Fintype.card K^(j*(2*Fintype.card Y+l)-1) :=
    (card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).trans (card_mark l jp _ _)
  have size := card_le_card sub
  rw [card_biUnion dis] at size
  simp only [cards,sum_const,smul_eq_mul] at size
  refine (Nat.add_le_add_left size Aᶜ.card).trans_eq ?_
  rw [card_compl_add_card,Fintype.card_prod,card_ambient l K Y jp]

end
end Green40Record.RFSpread

/- Injective templates attain the full cut. Taking one tagged copy
at each support position gives an exact shell representation. -/
namespace Green40Record.RFSpread
open Finset RFChar
open scoped Classical
noncomputable section
variable (l : ℕ)

variable {K Y E I : Type} [Field K] [Fintype K] [Fintype Y] {j : ℕ}
  {head : E → Y} {slope : E → K} {s : E → Fin j ↪ I}
  {f : RankTrial (U l head slope s) (2*Fintype.card Y+l)} {e : E}

def columns (u : I → Y) (head : E → Y) (slope : E → K) (s : E → Fin j ↪ I)
    (f : RankTrial (U l head slope s) (2*Fintype.card Y+l))
    (p : I × (Fin (2*Fintype.card Y+l) → K)) : Y × Ambient l K Y j :=
  (u p.1, (f p.1 p.2).val)

theorem cut_hit (jp : 1 ≤ j) (inj : Function.Injective (rankMix (U l head slope s) (s e) f))
    {z} (hz : z ∈ cut l j (head e) (slope e)) :
    ∃ x, rankMix (U l head slope s) (s e) f x = z := by
  let W := cut l j (head e) (slope e)
  let mix := rankMix (U l head slope s) (s e) f
  have lands (x) : mix x ∈ W := by
    change (∑ a, (f (s e a) (x a)).val) ∈ W
    exact W.sum_mem (fun a _ => (mem_U l).mp (f (s e a) (x a)).property e a rfl)
  let g := fun x => (⟨mix x,lands x⟩ : W)
  have bij : Function.Bijective g := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun _ _ h => inj (congrArg Subtype.val h),?_⟩
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,←pow_mul,
      mul_comm (2*Fintype.card Y+l),card_cut l jp]
  obtain ⟨x,hx⟩ := bij.surjective ⟨z,hz⟩
  exact ⟨x,congrArg Subtype.val hx⟩

variable [Fintype I] [AddCommGroup Y] {u : I → Y}

end
end Green40Record.RFSpread

end Astra
