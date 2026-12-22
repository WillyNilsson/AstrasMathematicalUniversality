import V88.TracePair

/-! A finite set of possible slopes suffices, even if the price
space and the set of possible intercepts are infinite. -/
namespace V88.TraceLoss
open Filter
noncomputable section

variable {Ω : Type*}

theorem tail {b s : Ω → ℝ} {a d : ℝ} (start : Minimum b a)
    (bot : Minimum s d) (fin : (Set.range s).Finite)
    {f : ℕ → ℝ} (best : ∀ n : ℕ, Minimum (fun p => b p+n*s p) (f n)) :
    ∃ p, s p = d ∧ (∀ q, s q = d → b p ≤ b q) ∧
      ∀ᶠ n : ℕ in atTop, f n = b p+n*d := by
  obtain ⟨x,hx⟩ := bot.2
  have far : ∀ᶠ n : ℕ in atTop, ∀ e ∈ Set.range s, d < e → b x-a < n*(e-d) := by
    refine fin.eventually_all.mpr fun e _ => ?_
    by_cases h : d < e
    · obtain ⟨n,hn⟩ := exists_nat_gt ((b x-a)/(e-d))
      refine (eventually_ge_atTop n).mono fun k hk _ => ?_
      exact (div_lt_iff₀ (sub_pos.mpr h)).mp (hn.trans_le (by exact_mod_cast hk))
    · exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨n,hn⟩ := far.exists
  obtain ⟨p,hp⟩ := (best n).2
  have near (j : ℕ) (hj : ∀ e ∈ Set.range s, d < e → b x-a < j*(e-d))
      (q : Ω) (hq : b q+j*s q = f j) : s q = d := by
    refine le_antisymm (le_of_not_gt fun lt => ?_) (bot.1 q)
    have m := (best j).1 x
    dsimp at m
    rw [hx] at m
    linarith only [hj (s q) ⟨q,rfl⟩ lt,m,hq,start.1 q]
  have sp := near n hn p hp
  dsimp at hp
  rw [sp] at hp
  have bp (q : Ω) (sq : s q = d) : b p ≤ b q := by
    have m := (best n).1 q
    dsimp at m
    rw [sq] at m
    linarith only [m,hp]
  refine ⟨p,sp,bp,far.mono fun k hk => ?_⟩
  obtain ⟨q,hq⟩ := (best k).2
  have sq := near k hk q hq
  have m := (best k).1 p
  dsimp at hq m
  rw [sp] at m
  rw [sq] at hq
  linarith only [m,hq,bp q sq]

end
end V88.TraceLoss
