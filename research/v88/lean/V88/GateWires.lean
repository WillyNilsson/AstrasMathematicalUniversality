import V88.GateLocal

/-! The elementary connection between common binary multipliers
and the whole-plane maximum, given the anchor limit. -/
namespace V88.Gate
open Filter Topology

variable {M : Type*} [CommMonoid M] (P : M → ℝ) (G D : M → ℕ → M)
  {a : ℝ} (pos : 0 < a) (h : Data P G D) (A B : ℕ → M)

def crossed (n : ℕ) := (A n*B n)^n

def wireStable (a : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → stable P G D a (A n) ∧ stable P G D a (B n)

include pos h in
theorem wire_exact (hs : wireStable P G D A B a) (x : M) {n : ℕ} (hn : 0 < n) :
    P (x*crossed A B n) = P x + n*(P (A n)+P (B n)) := by
  obtain ⟨hl,hr⟩ := hs n hn
  have l := (iff_add P G D pos h _).mp hl
  have r := (iff_add P G D pos h _).mp hr
  suffices ∀ k : ℕ, P (x*(A n*B n)^k) = P x+k*(P (A n)+P (B n)) from this n
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← mul_assoc,← mul_assoc,r,l,ih,Nat.cast_succ]
    ring

include pos h in
theorem wire_iff (Q : M → ℝ)
    (anchor : ∀ x, Tendsto (fun n => P (x*crossed A B n)-n*(P (A n)+P (B n)))
      atTop (𝓝 (Q x)))
    (pinned : ∀ n : ℕ, 0 < n → ∀ x,
      Q (x*A n) = Q x+Q (A n) ∧ Q (x*B n) = Q x+Q (B n)) :
    wireStable P G D A B a ↔ P = Q := by
  constructor
  · intro hs
    funext x
    apply tendsto_nhds_unique _ (anchor x)
    refine (tendsto_const_nhds (x := P x)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [wire_exact P G D pos h A B hs _ hn,add_sub_cancel_right]
  · rintro rfl n hn
    rw [iff_add P G D pos h,iff_add P G D pos h]
    exact ⟨fun x => (pinned n hn x).1,fun x => (pinned n hn x).2⟩

include pos h in
theorem all_iff :
    (∀ z, stable P G D a z) ↔ ∀ x z, P (x*z) = P x + P z := by
  simp only [iff_add P G D pos h]
  exact forall_comm

end V88.Gate
