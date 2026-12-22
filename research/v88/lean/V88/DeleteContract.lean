import V88.RequireColumn

/-! A pointwise identity for four optima on actual linear lists.
In the pinned optima the mandatory pivot realizes contraction. -/

namespace V88.Readings

open Finset Submodule
open scoped Classical

variable {ι V : Type} (K : Type) [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (v : ι → V) (w : ι → ℝ)

theorem delete_contract {s : Finset ι} {i : ι} (hi : i ∈ s) (ne : v i ≠ 0) :
    ∃ b d f : Finset ι, best K v w s b ∧ best K v w (s.erase i) d ∧
      eligible K v s f ∧ i ∈ f ∧ f.card = b.card ∧
      (∀ a, eligible K v s a → i ∈ a → a.card = b.card →
        ∑ j ∈ a, w j ≤ ∑ j ∈ f, w j) ∧
      (∀ a, eligible K v s a → i ∈ a →
        up (fun j => w j-w i) a ≤ up (fun j => w j-w i) f) ∧
      (∑ j ∈ b, w j) = (∑ j ∈ f, w j) +
         (up (fun j => w j-w i) d - up (fun j => w j-w i) f) := by
  obtain ⟨k,_,ht⟩ := s.exists_max_image w ⟨i,hi⟩
  let m := w k+1
  have hm (j : ι) (hj : j ∈ s) : w j < m := (ht j hj).trans_lt (lt_add_one _)
  obtain ⟨b,hb⟩ := greedy K v w s
  obtain ⟨d,hd⟩ := greedy K v w (s.erase i)
  obtain ⟨f,hf⟩ := greedy K v (raised w i m) s
  have hfi := contains w i m K v hi ne hm hf
  have card : f.card = b.card := by rw [best_card K v _ hf, best_card K v _ hb]
  refine ⟨b,d,f,hb,hd,⟨hf.1,hf.2.1⟩,hfi,card,?_,?_,?_⟩
  · intro a ha hai ha'
    exact weighted_le w a f (ha'.trans card.symm) (pinned w i m K v hi ne hm hf ha hai)
  · intro a ha hai
    apply up_le
    intro x _
    rw [high_shift, high_shift]
    exact pinned w i m K v hi ne hm hf ha hai _
  apply pivot_sum w b d f card.symm
  · intro x hx
    have hh : (high (raised w i m) f x).card = (high w b x).card := by
      change ((f.filter _).card = (b.filter _).card)
      rw [← rank_at K v _ hf, ← rank_at K v _ hb]
      exact congrArg (fun u => Module.finrank K (columns K v u)) (below w i m hx (hm i hi) s)
    have hq := hh
    rw [below w i m hx (hm i hi) f] at hq
    exact hq.symm
  intro x hx
  have he : high w s x = high w (s.erase i) x := by
    ext j
    simp only [high, mem_filter, mem_erase]
    constructor
    · rintro ⟨hj,hj'⟩
      exact ⟨⟨fun h => (h ▸ hj' : x < w i).not_ge hx,hj⟩,hj'⟩
    exact fun h => ⟨h.1.2,h.2⟩
  change (b.filter _).card = (d.filter _).card
  rw [← rank_at K v _ hb, ← rank_at K v _ hd]
  exact congrArg (fun u => Module.finrank K (columns K v u)) he

end V88.Readings
