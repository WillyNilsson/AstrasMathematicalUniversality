import V88.PackHeight

/-! Explicit packing of arbitrary bounded pair multipliers on two legs.
Different columns of one group only change the integral shift. -/
namespace V88.Pack
open Finset
noncomputable section

variable {X Y S : Type} [Fintype Y] [Fintype S]

def space (k h t : ℕ) := (k+(k+h+1))*t

theorem table (k h t : ℕ) (hk : 0 < k) (hm : Fintype.card Y ≤ Fintype.card S*t)
    (M : X → Y → ℝ) (hM : ∀ i j, |M i j| ≤ 1) :
    ∃ (a : S → X → ℝ) (b : S → Y → ℝ),
      (∀ s i, Height (space k h t) (a s i)) ∧ (∀ s j, Height (space k h t) (b s j)) ∧
      ∀ i j, ∃ (z : ℤ) (e : ℝ), |e| ≤ 1/2^(k+h) ∧
        M i j = (∑ s, a s i * b s j) + 2^k*z + e := by
  classical
  obtain ⟨f⟩ : Nonempty (Y ↪ S × Fin t) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm)
  let g (j : Y) := ((f j).1,(f j).2.val)
  have hg : Function.Injective g := by
    intro i j he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    exact f.injective (Prod.ext h1 (Fin.ext h2))
  let u (i : X) (s : S) (l : ℕ) := Function.extend g (M i) (fun _ => 0) (s,l)
  have hu (i : X) (s : S) (l : ℕ) : |u i s l| ≤ 1 := by
    by_cases hr : (s,l) ∈ Set.range g
    · obtain ⟨j,hj⟩ := hr
      unfold u
      rw [← hj,hg.extend_apply]
      exact hM i j
    · unfold u
      rw [Function.extend_apply' _ _ _ hr]
      simp
  let d := k+h+1
  let L := k+d
  let a (s : S) (i : X) := encode L d t (u i s)
  let b (s : S) (j : Y) : ℝ := if s = (f j).1 then 2^(L*(f j).2.val) else 0
  refine ⟨a,b,fun s i => encoded L d t (by omega) (by omega) (u i s) (hu i s),?_,?_⟩
  · intro s j
    unfold b
    split
    · exact shift L _ _ (f j).2.isLt
    · exact zero _
  · intro i j
    obtain ⟨z,e,he,hr⟩ := decode k h t hk _ (hu i (f j).1) (f j).2.val (f j).2.isLt
    have huj : u i (f j).1 (f j).2.val = M i j := hg.extend_apply _ _ j
    rw [huj] at hr
    refine ⟨z,e,he,?_⟩
    simpa [a,b,L,d] using hr

end
end V88.Pack
