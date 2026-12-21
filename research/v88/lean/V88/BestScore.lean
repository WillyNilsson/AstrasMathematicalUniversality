import V88.JoinScore

/-! The minimum cost over expressions and its universal property. -/
namespace V88.Charges
noncomputable section

variable {ι G : Type} [AddCommMonoid G] (c : ℕ) (g : ι → G) (w : ι → ℕ)

def covers := ∀ x : G, ∃ l : List ι, (l.map g).sum = x

def level (x : G) : ℕ :=
  sInf {n : ℕ | ∃ l : List ι, (l.map g).sum = x ∧ total c w l = n}

theorem attain (h : covers g) (x : G) :
    ∃ l : List ι, (l.map g).sum = x ∧ total c w l = level c g w x := by
  apply Nat.sInf_mem (s := {n : ℕ | ∃ l : List ι, (l.map g).sum = x ∧ total c w l = n})
  obtain ⟨l,hl⟩ := h x
  exact ⟨_,l,hl,rfl⟩

theorem upper (l : List ι) : level c g w (l.map g).sum ≤ total c w l :=
  Nat.sInf_le (s := {n : ℕ | ∃ k : List ι, (k.map g).sum = (l.map g).sum ∧ total c w k = n})
    ⟨l,rfl,rfl⟩

def legal (u : G → ℕ) := u 0 = 0 ∧ ∀ x y, u (x+y) ≤ join c (u x) (u y)

theorem base (i : ι) : level c g w (g i) ≤ w i := by
  have t := upper c g w [i]
  simpa [total, join, Nat.sub_le] using t

theorem law (h : covers g) : legal c (level c g w) := by
  refine ⟨Nat.eq_zero_of_le_zero ?_, ?_⟩
  · simpa [total] using upper c g w []
  intro x y
  obtain ⟨l,rfl,hl⟩ := attain c g w h x
  obtain ⟨k,rfl,hk⟩ := attain c g w h y
  have t := upper c g w (l ++ k)
  rwa [List.map_append, List.sum_append, combine, hl, hk] at t

theorem greatest (h : covers g) {u : G → ℕ} (a : legal c u)
    (b : ∀ i, u (g i) ≤ w i) (x : G) : u x ≤ level c g w x := by
  obtain ⟨l,rfl,hl⟩ := attain c g w h x
  rw [← hl]
  clear hl
  induction l with
  | nil => simp [a.1, total]
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, total]
    exact (a.2 _ _).trans (monotone (b i) ih)

theorem realizes {u : G → ℕ} (a : legal c u) : level c id u = u := by
  have h : covers (id : G → G) := fun x => ⟨[x],by simp⟩
  exact funext fun x => le_antisymm (base c id u x)
    (greatest c id u h a (fun _ => le_rfl) x)

end
end V88.Charges
