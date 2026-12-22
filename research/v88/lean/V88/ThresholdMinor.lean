import V88.BasisPrice

/-! Any maximizing basis computes the threshold. No preservation of
independence upon reduction is assumed. -/

namespace V88.Valued
open Matrix Finset

variable {K n ι : Type} [Field K] [Fintype n] [DecidableEq n]
    (v : AbsoluteValue K ℝ) (g : ι → n → K) (w : ι → ℝ)

def accessible (u : n → K) (z : ℝ) :=
  ∃ (a : n → ι) (d : n → K), u = ∑ i, d i • mat g a i ∧ fit v w a d z

def inserted (u : n → K) (t : ℝ) : Set ℝ :=
  {s | ∃ (a : n → ι) (j : n), ((mat g a).updateRow j u).det ≠ 0 ∧
        change v g w a j u t = s}

theorem threshold (hv : IsNonarchimedean v) (b : n → ι)
    (hb : (mat g b).det ≠ 0) (hm : cap v g w (price v g w b))
    (u : n → K) (hu : u ≠ 0) :
    ∃ z, IsGreatest {r | accessible v g w u r} z ∧
      ∀ t, IsGreatest (inserted v g w u t) (price v g w b + t - z) := by
  classical
  obtain ⟨c,hc⟩ := coordinates (mat g b) u hb
  let s : Finset n := univ.filter (fun i => c i ≠ 0)
  have he : s.Nonempty := by
    by_contra hn
    apply hu
    rw [hc]
    apply sum_eq_zero
    intro i hi
    have hz : c i = 0 := by
      by_contra h
      exact hn ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
    rw [hz,zero_smul]
  obtain ⟨j,hj,hmin⟩ := s.exists_min_image (fun i => w (b i) - Real.log (v (c i))) he
  let z := w (b j) - Real.log (v (c j))
  have fits : fit v w b c z := fun i h => hmin i (mem_filter.mpr ⟨mem_univ _,h⟩)
  have e := exact_pivot v g w b hb c u hc j (mem_filter.mp hj).2
  refine ⟨z,⟨⟨b,c,hc,fits⟩,?_⟩,?_⟩
  · intro r hr
    obtain ⟨a,d,had,hd⟩ := hr
    have k := upper v g w hv hm a d hd u had b j 0 (e 0).1
    rw [(e 0).2] at k
    unfold z
    linarith
  intro t
  refine ⟨⟨b,j,(e t).1,(e t).2⟩,?_⟩
  rintro _ ⟨a,i,hn,rfl⟩
  exact upper v g w hv hm b c fits u hc a i t hn

end V88.Valued
