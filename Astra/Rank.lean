/-
Adapted from Guillaume Baud (@Norm90732), Green40.green_40.f_eq_one_for_all.lean.
Apache-2.0. See LICENSE-Baud and NOTICE.md for source and modifications.
-/
module

public import Astra.Heads

@[expose] public section

namespace Astra

namespace Green40Record.RFChar
open Finset
open scoped Classical
noncomputable section

variable {F H I : Type} [Field F] [AddCommGroup H] [Module F H]
  {T : I → Submodule F H} {j t : ℕ} {s : Fin j ↪ I}

abbrev RankTrial (T : I → Submodule F H) (t : ℕ) :=
  ∀ i, (Fin t → F) →ₗ[F] ↥(T i)

def rankMix (T : I → Submodule F H) (s : Fin j ↪ I) (f : RankTrial T t) :
    (Fin j → Fin t → F) →ₗ[F] H where
  toFun x := ∑ a, ((f (s a) (x a) : T (s a)) : H)
  map_add' x y := by simp [sum_add_distrib]
  map_smul' c x := by simp [smul_sum]

def rankEvaluate (T : I → Submodule F H) (s : Fin j ↪ I) (x : Fin j → Fin t → F) :
    RankTrial T t →ₗ[F] H where
  toFun f := rankMix T s f x
  map_add' f g := by simp [rankMix,sum_add_distrib]
  map_smul' c f := by simp [rankMix,smul_sum]

theorem rank_reach (T : I → Submodule F H) (s : Fin j ↪ I) (x : Fin j → Fin t → F)
    (a : Fin j) (nz : x a ≠ 0) :
    T (s a) ≤ LinearMap.range (rankEvaluate T s x) := by
  intro y hy
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one F nz
  let g : (Fin t → F) →ₗ[F] T (s a) := p.smulRight ⟨y,hy⟩
  let f : RankTrial T t := Pi.single (s a) g
  refine ⟨f,?_⟩
  change (∑ b, ((f (s b) (x b) : T (s b)) : H)) = y
  rw [sum_eq_single a]
  · simp [f,g,hp]
  · intro b _ ne
    have sep : s b ≠ s a := s.injective.ne ne
    simp [f,Pi.single_eq_of_ne sep]
  · simp

theorem rank_surjects (T : I → Submodule F H) (s : Fin j ↪ I) (x : Fin j → Fin t → F)
    (full : ∀ a, x a ≠ 0) :
    (⨆ a, T (s a)) ≤ LinearMap.range (rankEvaluate T s x) :=
  iSup_le fun a => rank_reach T s x a (full a)

end
end Green40Record.RFChar

/- Kernel size controls the probability of a fixed input being a
witness, and every failed trial produces at least q−1 witnesses. -/
namespace Green40Record.RFChar
open Finset
open scoped Classical
noncomputable section

variable {F H I : Type} [Field F] [AddCommGroup H] [Module F H]
  {T : I → Submodule F H} {j t : ℕ} {s : Fin j ↪ I}

variable [Fintype I] [Fintype F] [Fintype H]

variable {A : Type} [AddCommGroup A] [Module F A] [Fintype A]

omit [Fintype H] in
theorem rank_kernel_size (L : A →ₗ[F] H) :
    (univ.filter (fun x => L x = 0)).card * Fintype.card (LinearMap.range L) =
      Fintype.card A := by
  have eq : (univ.filter (fun x => L x = 0)).card = Fintype.card (LinearMap.ker L) := by
    simp only [Fintype.card_subtype,LinearMap.mem_ker]
  rw [eq,Module.card_eq_pow_finrank (K:=F) (V:=LinearMap.ker L),
    Module.card_eq_pow_finrank (K:=F) (V:=LinearMap.range L),
    Module.card_eq_pow_finrank (K:=F) (V:=A),←pow_add,add_comm,L.finrank_range_add_finrank_ker]

omit [Fintype H] in
theorem rank_many (L : A →ₗ[F] H) (bad : ¬ Function.Injective L) :
    Fintype.card F-1 ≤ (univ.filter fun x => x ≠ 0 ∧ L x = 0).card := by
  obtain ⟨x,y,eq,ne⟩ := Function.not_injective_iff.mp bad
  let z := x-y
  have nz : z ≠ 0 := sub_ne_zero.mpr ne
  have vanish : L z = 0 := by simp [z,eq]
  have inj : Function.Injective (fun c : F => c • z) := by
    intro a b h
    change a • z=b • z at h
    exact sub_eq_zero.mp ((smul_eq_zero.mp (show (a-b) • z = 0 by
      rw [sub_smul,h,sub_self])).resolve_right nz)
  have sub : (univ.erase (0:F)).image (fun c => c • z) ⊆ univ.filter fun x => x ≠ 0 ∧ L x = 0 := by
    intro w hw
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hw
    exact mem_filter.mpr ⟨mem_univ _,smul_ne_zero (mem_erase.mp hc).1 nz,by simp [vanish]⟩
  have count := card_le_card sub
  rwa [card_image_of_injective _ inj,card_erase_of_mem (mem_univ _),card_univ] at count

scoped instance rankTrialFintype (T : I → Submodule F H) (t : ℕ) : Fintype (RankTrial T t) :=
  Fintype.ofInjective (fun f : RankTrial T t => fun (i : I) (x : Fin t → F) => (f i x : H))
    (by
      intro f g h
      funext i
      exact LinearMap.ext fun x => Subtype.ext (congrFun (congrFun h i) x))

theorem rank_test (T : I → Submodule F H) (s : Fin j ↪ I) (x : Fin j → Fin t → F)
    {n : ℕ} (large : n ≤ Fintype.card (LinearMap.range (rankEvaluate T s x))) :
    (univ.filter (fun f => rankMix T s f x = 0)).card * n ≤ Fintype.card (RankTrial T t) :=
  (Nat.mul_le_mul_left _ large).trans_eq (rank_kernel_size (rankEvaluate T s x))

end
end Green40Record.RFChar

/- The nonzero inputs split into full words and words with at least
one zero coordinate. The latter use a union bound over j positions. -/
namespace Green40Record.RFChar
open Finset
open scoped Classical
noncomputable section

variable {F H I : Type} [Field F] [AddCommGroup H] [Module F H]
  {T : I → Submodule F H} {j t : ℕ} {s : Fin j ↪ I}

variable [Fintype I] [Fintype F] [Fintype H]

theorem rank_zero_size (F : Type) [Field F] [Fintype F] (t : ℕ) (a : Fin j) :
    (univ.filter (fun x : Fin j → Fin t → F => x a=0)).card ≤ Fintype.card F^((j-1)*t) := by
  let D := univ.filter (fun x : Fin j → Fin t → F => x a=0)
  let f := fun p : ↥D × (Fin t → F) => p.1.val+Pi.single a p.2
  have read (p : ↥D × (Fin t → F)) : f p a=p.2 := by
    simp only [f,Pi.add_apply,(mem_filter.mp p.1.property).2,Pi.single_eq_same,zero_add]
  have inj : Function.Injective f := by
    rintro ⟨u,y⟩ ⟨v,z⟩ h
    have eq : y = z := (read (u,y)).symm.trans ((congrFun h a).trans (read (v,z)))
    subst z
    exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl
  have bound := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_fun,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,←pow_mul,mul_comm t j] at bound
  have decomp : j*t = (j-1)*t+t := by rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel
    (show 1 ≤ j by have := a.isLt;omega)]
  rw [decomp,pow_add] at bound
  exact Nat.le_of_mul_le_mul_right bound (by positivity)

def rankPartial (F : Type) [Field F] [Fintype F] (j t : ℕ) :=
  univ.filter fun x : Fin j → Fin t → F => x ≠ 0 ∧ ¬ ∀ a, x a ≠ 0

def rankFull (F : Type) [Field F] [Fintype F] (j t : ℕ) :=
  univ.filter fun x : Fin j → Fin t → F => x ≠ 0 ∧ ∀ a, x a ≠ 0

theorem rank_partial_size (large : j ≤ Fintype.card F) (t : ℕ) :
    (rankPartial F j t).card ≤ Fintype.card F^((j-1)*t+1) := by
  let S := fun a : Fin j => univ.filter fun x : Fin j → Fin t → F => x a=0
  have sub : rankPartial F j t ⊆ univ.biUnion S := by
    intro x hx
    have h := (mem_filter.mp hx).2.2
    push Not at h
    obtain ⟨a,eq⟩ := h
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
  apply (card_le_card sub).trans
  apply (card_biUnion_le_card_mul _ S _ fun a _ => rank_zero_size F t a).trans
  rw [card_univ,Fintype.card_fin,pow_succ']
  exact Nat.mul_le_mul_right _ large

theorem rank_full_size (F : Type) [Field F] [Fintype F] (j t : ℕ) :
    (rankFull F j t).card ≤ Fintype.card F^(j*t) :=
  (card_le_univ _).trans_eq (by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,←pow_mul,mul_comm])

end
end Green40Record.RFChar

/- Bound the total number of kernel certificates over all simultaneous
trials. One unit of expected loss comes from each of the two strata. -/
namespace Green40Record.RFChar
open Finset
open scoped Classical
noncomputable section

variable {F H I : Type} [Field F] [AddCommGroup H] [Module F H]
  {T : I → Submodule F H} {j t : ℕ} {s : Fin j ↪ I}

variable [Fintype I] [Fintype F] [Fintype H]

theorem rank_stratum (T : I → Submodule F H) (s : Fin j ↪ I)
    (D : Finset (Fin j → Fin t → F)) {n : ℕ} (np : 0 < n) (small : D.card ≤ n)
    (large : ∀ x ∈ D, n ≤ Fintype.card (LinearMap.range (rankEvaluate T s x))) :
    (∑ x ∈ D, (univ.filter (fun f => rankMix T s f x = 0)).card) ≤
      Fintype.card (RankTrial T t) := by
  have step := sum_le_sum fun x hx => rank_test T s x (large x hx)
  rw [←sum_mul,sum_const,smul_eq_mul] at step
  apply Nat.le_of_mul_le_mul_right _ np
  exact step.trans ((Nat.mul_le_mul_right _ small).trans_eq (mul_comm ..))

omit [Fintype I] [Fintype F] [Fintype H] in
theorem rank_space_card {U W : Submodule F H} [Fintype U] [Fintype W] (le : U ≤ W) :
    Fintype.card U ≤ Fintype.card W :=
  Fintype.card_le_of_injective _ (Submodule.inclusion_injective le)

theorem rank_witness_sum (T : I → Submodule F H) (s : Fin j ↪ I) (t : ℕ)
    (big : ∀ i, Fintype.card F^((j-1)*t+1) ≤ Fintype.card (T i))
    (span : Fintype.card F^(j*t) ≤ Fintype.card (⨆ a, T (s a) : Submodule F H))
    (large : j ≤ Fintype.card F) :
    (∑ x ∈ univ.filter (fun x : Fin j → Fin t → F => x ≠ 0),
      (univ.filter fun f => rankMix T s f x=0).card) ≤ 2*Fintype.card (RankTrial T t) := by
  have first := rank_stratum T s (rankPartial F j t) (by positivity)
    (rank_partial_size large t) (by
      intro x hx
      have nz := (mem_filter.mp hx).2.1
      obtain ⟨a,ha⟩ := Function.ne_iff.mp nz
      exact (big (s a)).trans (rank_space_card (rank_reach T s x a ha)))
  have second := rank_stratum T s (rankFull F j t) (by positivity)
    (rank_full_size F j t) (fun x hx =>
      span.trans (rank_space_card (rank_surjects T s x (mem_filter.mp hx).2.2)))
  have dis : Disjoint (rankPartial F j t) (rankFull F j t) := disjoint_left.mpr
    (fun _ h k => (mem_filter.mp h).2.2 (mem_filter.mp k).2.2)
  have eq : univ.filter (fun x : Fin j → Fin t → F => x ≠ 0) =
      rankPartial F j t ∪ rankFull F j t := by
    ext x
    simp only [rankPartial,rankFull,mem_filter,mem_univ,true_and,mem_union]
    tauto
  rw [eq,sum_union dis,two_mul]
  exact Nat.add_le_add first second

end
end Green40Record.RFChar

/- One trial family shared among all prescribed supports. The failure
rate bound 2/(q−1) is independent of the size of this family. -/
namespace Green40Record.RFChar
open Finset
open scoped Classical
noncomputable section

variable {F H I : Type} [Field F] [AddCommGroup H] [Module F H]
  {T : I → Submodule F H} {j t : ℕ} {s : Fin j ↪ I}

variable [Fintype I] [Fintype F] [Fintype H]

theorem swap_count {A B : Type} (D : Finset A) (Y : Finset B) (p : A → B → Prop)
    [∀ a b, Decidable (p a b)] :
    (∑ a ∈ D, (Y.filter (fun b => p a b)).card) =
      ∑ b ∈ Y, (D.filter (fun a => p a b)).card := by
  calc
    _ = ∑ a ∈ D, ∑ b ∈ Y, if p a b then 1 else 0 := by simp
    _ = _ := by rw [sum_comm];simp

theorem rank_bound (T : I → Submodule F H) (s : Fin j ↪ I) (t : ℕ)
    (big : ∀ i, Fintype.card F^((j-1)*t+1) ≤ Fintype.card (T i))
    (span : Fintype.card F^(j*t) ≤ Fintype.card (⨆ a, T (s a) : Submodule F H))
    (large : j ≤ Fintype.card F) :
    (Fintype.card F-1)*(univ.filter (fun f : RankTrial T t =>
      ¬ Function.Injective (rankMix T s f))).card ≤ 2*Fintype.card (RankTrial T t) := by
  let D := univ.filter (fun x : Fin j → Fin t → F => x ≠ 0)
  let Y := univ.filter (fun f : RankTrial T t => ¬ Function.Injective (rankMix T s f))
  have each (f : RankTrial T t) (hf : f ∈ Y) :
      Fintype.card F-1 ≤ (D.filter (fun x => rankMix T s f x=0)).card := by
    apply (rank_many (rankMix T s f) (mem_filter.mp hf).2).trans
    apply card_le_card
    intro x hx
    simp only [D,mem_filter,mem_univ,true_and] at hx ⊢
    exact hx
  have step := sum_le_sum each
  rw [sum_const,smul_eq_mul,mul_comm] at step
  apply step.trans
  apply le_trans (sum_le_sum_of_subset (subset_univ _))
  rw [swap_count _ _ (fun f x => rankMix T s f x=0)]
  exact rank_witness_sum T s t big span large

theorem rank_average {E : Type} [Fintype E]
    (T : I → Submodule F H) (s : E → Fin j ↪ I) (t : ℕ)
    (big : ∀ i, Fintype.card F^((j-1)*t+1) ≤ Fintype.card (T i))
    (span : ∀ e, Fintype.card F^(j*t) ≤ Fintype.card (⨆ a, T (s e a) : Submodule F H))
    (large : j ≤ Fintype.card F) :
    ∃ f : RankTrial T t, (Fintype.card F-1)*(univ.filter (fun e =>
      ¬ Function.Injective (rankMix T (s e) f))).card ≤ 2*Fintype.card E := by
  let p := fun (e : E) (f : RankTrial T t) => ¬ Function.Injective (rankMix T (s e) f)
  have step := sum_le_sum (s:=univ) fun e _ => rank_bound T (s e) t big (span e) large
  have bound :
      (∑ f : RankTrial T t, (Fintype.card F-1)*(univ.filter fun e => p e f).card) ≤
      ∑ _ : RankTrial T t, 2*Fintype.card E := by
    rw [←mul_sum,←swap_count _ _ p,sum_const,smul_eq_mul,card_univ]
    rw [←mul_sum,sum_const,smul_eq_mul,card_univ] at step
    exact step.trans_eq (by ring)
  obtain ⟨f,_,h⟩ := exists_le_of_sum_le univ_nonempty bound
  exact ⟨f,h⟩

end
end Green40Record.RFChar

end Astra
