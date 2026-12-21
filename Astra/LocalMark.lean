/-
The marks and rank estimates adapt Guillaume Baud (@Norm90732),
Green40.green_40.f_eq_one_for_all.lean, Apache-2.0. See NOTICE.md.
-/
module

public import Astra.LocalSpan

/-!
# Counting compressed hyperplanes and marked sets
-/
@[expose] public section

namespace Astra.Hamming.LocalPlanes
open Finset Green40Record Green40Record.RFSpread
open scoped Classical
noncomputable section

variable {m r d c n : ℕ} {Y K L E : Type} [Field K] [Field L]

variable [Algebra K L] [Fintype L] [Fintype K] [Fintype Y]
  {ι : Y ↪ L} {θ : L →ₗ[K] K}

omit [Field K] [Field L] [Algebra K L] in
theorem spaceCard (ord : Fintype.card L = Fintype.card K^c) (rp : 1 ≤ r) (d : ℕ) :
    Fintype.card (Space K L r c d) = Fintype.card K^(r*(2*c*d)+1) := by
  simp only [Space,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ord,←pow_mul,←pow_add]
  congr 1
  linarith only [congrArg (fun x => x*(2*c*d)) (Nat.sub_add_cancel rp)]

omit [Fintype K] [Fintype L] in
theorem onto (pres : Prescribes ι θ r c d) (dp : 0 < d) (y : Y) (v : K × K) :
    ∃ z, (project ι θ r c d z).1 y = v := by
  obtain ⟨z,h⟩ := pres {y} (by rwa [card_singleton]) (fun _ => v)
  exact ⟨z,h _ (mem_singleton_self _)⟩

theorem sliceCard (pres : Prescribes ι θ r c d) (ord : Fintype.card L = Fintype.card K^c)
    (rp : 1 ≤ r) (dp : 0 < d) (y : Y) (v : K) :
    Fintype.card (slice ι θ r c d y v) = Fintype.card K^(r*(2*c*d)) := by
  let f := (defect 0 r y v).comp (project ι θ r c d)
  have sur : Function.Surjective f := by
    intro w
    obtain ⟨z,hz⟩ := onto pres dp y (0,w)
    exact ⟨z,by simp [f,defect,hz]⟩
  change Fintype.card (LinearMap.ker f) = _
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α:=K))
  rw [card_ker f sur,spaceCard ord rp,pow_succ]

def patch (ι : Y ↪ L) (θ : L →ₗ[K] K) (r c d : ℕ) (y : Y) (v : K) :=
  univ.filter fun z : Space K L r c d =>
    z ∈ slice ι θ r c d y v ∧ ((project ι θ r c d z).1 y).1 ≠ 0

theorem patchMem {y : Y} {v : K} {z : Space K L r c d} :
    z ∈ patch ι θ r c d y v ↔ project ι θ r c d z ∈ mark 0 r y v := by
  simp [patch,mem_mark,slice]

theorem patchDisjoint (ι : Y ↪ L) (θ : L →ₗ[K] K) (r c d : ℕ)
    (y : Y) {a b : K} (ne : a ≠ b) :
    Disjoint (patch ι θ r c d y a) (patch ι θ r c d y b) := by
  exact disjoint_left.mpr fun _ h g => disjoint_left.mp (disjoint_mark 0 r y ne)
    (patchMem.mp h) (patchMem.mp g)

theorem patchCard (pres : Prescribes ι θ r c d) (ord : Fintype.card L = Fintype.card K^c)
    (rp : 1 ≤ r) (dp : 0 < d) (cp : 0 < c) (y : Y) (v : K) :
    (patch ι θ r c d y v).card = (Fintype.card K-1)*Fintype.card K^(r*(2*c*d)-1) := by
  let k := r*(2*c*d)
  have pos : 0 < k := by unfold k;positivity
  have eq : k-1+1 = k := by omega
  let A := project ι θ r c d
  let f := (eval 0 K r y).comp A
  let Z := LinearMap.ker f
  have zcard : Fintype.card Z = Fintype.card K^(k-1) := by
    apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α:=K × K))
    rw [card_ker f (onto pres dp y),spaceCard ord rp,Fintype.card_prod,
      ←mul_assoc (Fintype.card K^(k-1)),←pow_succ,eq,←pow_succ]
  have decomp : (patch ι θ r c d y v).card + Fintype.card Z =
      Fintype.card (slice ι θ r c d y v) := by
    let T := univ.filter fun z : Space K L r c d => z ∈ slice ι θ r c d y v
    have split := card_filter_add_card_filter_not (s:=T) (fun z => ((A z).1 y).1 ≠ 0)
    have first : T.filter (fun z => ((A z).1 y).1 ≠ 0) = patch ι θ r c d y v := by
      ext z
      simp [T,patch,A]
    have rest : T.filter (fun z => ¬((A z).1 y).1 ≠ 0) =
        univ.filter (fun z : Space K L r c d => z ∈ Z) := by
      ext z
      simp only [T,Z,mem_filter,mem_univ,true_and,not_not,slice,Submodule.mem_comap,
        mem_cut,LinearMap.mem_ker]
      change ((A z).1 y).2 = v*((A z).1 y).1 ∧ ((A z).1 y).1 = 0 ↔ (A z).1 y = 0
      rw [Prod.ext_iff]
      simp only [Prod.fst_zero,Prod.snd_zero]
      constructor
      · rintro ⟨a,b⟩; exact ⟨b,by rw [a,b,mul_zero]⟩
      · rintro ⟨a,b⟩; exact ⟨by rw [a,b,mul_zero],a⟩
    rw [first,rest] at split
    simpa only [T,Fintype.card_subtype] using split
  rw [zcard,sliceCard pres ord rp dp,show r*(2*c*d) = k from rfl] at decomp
  rw [Nat.sub_mul,one_mul,mul_comm (Fintype.card K),←pow_succ,eq]
  exact Nat.eq_sub_of_add_eq decomp

end
end Astra.Hamming.LocalPlanes
