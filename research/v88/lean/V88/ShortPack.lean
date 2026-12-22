import V88.ShortBall

/-! Disjoint translates and extraction of a set of rows on which
each sufficiently large subset represents small multiples of every row. -/
namespace V88.Short
open Finset
open scoped Classical
noncomputable section

variable {X G : Type} [Fintype X] [AddCommGroup G] (u : X → G)

def Rich (d R : ℕ) (S : Finset X) : Prop :=
  ∀ T ⊆ S, S.card ≤ d*T.card → ∀ x ∈ S,
    ∃ j : ℕ, 0 < j ∧ j ≤ R ∧ (j:ℤ) • u x ∈ ball u T R

variable {S T : Finset X} {x : X} {a b d R : ℕ}

theorem pack (ht : T ⊆ S) (hx : x ∈ S) (hab : a ≤ b) (hb : b+b ≤ R)
    (miss : ∀ j : ℕ, 0 < j → j ≤ R → (j:ℤ) • u x ∉ ball u T R) :
    a * (ball u T b).card ≤ (ball u S (b+b)).card := by
  let f : ℕ × G → G := fun z => (z.1:ℤ) • u x + z.2
  have oneWay {j k : ℕ} {g h : G} (hj : j < a) (hg : g ∈ ball u T b)
      (hh : h ∈ ball u T b) (he : (j:ℤ) • u x + g = (k:ℤ) • u x + h) : j ≤ k := by
    by_contra! hlt
    apply miss (j-k) (by omega) (by omega)
    have he' : ((j-k : ℕ):ℤ) • u x = h-g := by
      rw [Nat.cast_sub hlt.le,sub_smul,sub_eq_sub_iff_add_eq_add]
      exact he.trans (add_comm _ _)
    rw [he']
    exact grow u (Finset.Subset.refl _) hb (sub u hh hg)
  let A := (Finset.range a) ×ˢ ball u T b
  have hinj : Set.InjOn f ↑A := by
    rintro ⟨j,g⟩ hj ⟨k,h⟩ hk he
    obtain ⟨hj,hg⟩ := Finset.mem_product.mp hj
    obtain ⟨hk,hh⟩ := Finset.mem_product.mp hk
    have eq := le_antisymm (oneWay (mem_range.mp hj) hg hh he)
      (oneWay (mem_range.mp hk) hh hg he.symm)
    change j = k at eq
    subst k
    exact Prod.ext rfl (add_left_cancel he)
  have incl : A.image f ⊆ ball u S (b+b) := by
    intro g hg
    obtain ⟨⟨j,y⟩,hp,rfl⟩ := mem_image.mp hg
    obtain ⟨hj,hy⟩ := Finset.mem_product.mp hp
    exact add u (singleton u hx j (le_trans (mem_range.mp hj).le hab)) (grow u ht le_rfl hy)
  have hc := Finset.card_le_card incl
  rw [card_image_iff.mpr hinj] at hc
  unfold A at hc
  rw [Finset.card_product,Finset.card_range] at hc
  exact hc

theorem select (d R a k : ℕ) (hd : 0 < d) (hR : 2^k*a ≤ R)
    (S : Finset X) (hS : S.Nonempty)
    (hc : (ball u S (2^k*a)).card < a^k) :
    ∃ T ⊆ S, T.Nonempty ∧ S.card ≤ d^k*T.card ∧ Rich u d R T := by
  induction k generalizing S with
  | zero =>
    rw [pow_zero a] at hc
    exact False.elim ((Finset.card_pos.mpr (nonempty u S _)).not_ge (Nat.lt_one_iff.mp hc).le)
  | succ k ih =>
    by_cases h : Rich u d R S
    · refine ⟨S,Finset.Subset.refl _,hS,?_,h⟩
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hd)
    unfold Rich at h
    push Not at h
    obtain ⟨T,ht,hsize,x,hx,miss⟩ := h
    have hne : T.Nonempty := by
      by_contra! hz
      simp [hz] at hsize
      exact hS.ne_empty hsize
    rw [pow_succ',Nat.mul_assoc,two_mul] at hR hc
    have hab : a ≤ 2^k*a := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have step := pack u ht hx hab hR miss
    have low : (ball u T (2^k*a)).card < a^k := by
      apply Nat.lt_of_mul_lt_mul_left (a := a)
      rw [pow_succ' a] at hc
      exact step.trans_lt hc
    obtain ⟨U,hu,hne',hcard,hr⟩ := ih (by omega) T hne low
    refine ⟨U,hu.trans ht,hne',hsize.trans ?_,hr⟩
    rw [pow_succ' d,Nat.mul_assoc]
    exact Nat.mul_le_mul_left d hcard

end
end V88.Short
