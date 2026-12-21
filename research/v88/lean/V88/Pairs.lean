import V88.Slope

/-!
Sharpness using singletons, mixed pairs, and spectators. We construct a form on
a finite set with the required multiplicities. Reindexing this form is separate.
-/

open Finset

namespace V88.Slope

variable {ι κ : Type}

def join (f : Form ι) (g : Form κ) : Form (ι ⊕ κ) :=
  MultilinearMap.uncurrySum (N := fun _ => Point) (f.smulRight g)

theorem join_apply (f : Form ι) (g : Form κ) (v : ι ⊕ κ → Point) :
    join f g v = f (fun i => v (.inl i)) * g (fun j => v (.inr j)) := by
  rw [join, MultilinearMap.uncurrySum_apply, MultilinearMap.smulRight_apply]
  rfl

/-- Some ordering of a copies of C(true) and b copies of C(false) achieves the stated height. -/
def Attains (C : Bool → Point) (a b p L : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (tag : ι → Bool) (f : Form ι),
    count tag true = a ∧ count tag false = b ∧
    Kills f (fun i => C (tag i)) p ∧
    f (fun _ => unit) ≠ 0 ∧ Bounded f L

variable {C : Bool → Point} {a b c d p q L M : ℕ}

theorem Attains.mul (h : Attains C a b p L) (g : Attains C c d q M) :
    Attains C (a+c) (b+d) (p+q) (L*M) := by
  obtain ⟨ι, _, t, f, ha, hb, kf, ef, bf⟩ := h
  obtain ⟨κ, _, s, l, hc, hd, kl, el, bl⟩ := g
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim t s, join f l, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ha, ← hc]
    unfold count
    rw [Fintype.sum_sum_type]
    rfl
  · rw [← hb, ← hd]
    unfold count
    rw [Fintype.sum_sum_type]
    rfl
  · intro v hv
    let x := fun i => v (.inl i)
    let y := fun j => v (.inr j)
    have hsum : changed (fun i => C (t i)) x +
        changed (fun j => C (s j)) y < p + q := by
      unfold changed at hv ⊢
      rw [Fintype.sum_sum_type] at hv
      exact hv
    rw [join_apply]
    by_cases h : changed (fun i => C (t i)) x < p
    · exact mul_eq_zero_of_left (kf x h) _
    · exact mul_eq_zero_of_right _ (kl y (by omega))
  · rw [join_apply]
    exact mul_ne_zero ef el
  · intro v hv
    rw [join_apply, Int.natAbs_mul]
    exact Nat.mul_le_mul (bf _ fun i => hv (.inl i)) (bl _ fun j => hv (.inr j))

theorem empty : Attains C 0 0 0 1 := by
  let f : Form Empty := (MultilinearMap.mkPiRing ℤ Empty (1 : ℤ)).compLinearMap
    (fun _ => LinearMap.snd ℤ ℤ ℤ)
  have he (v) : f v = 1 := by simp [f]
  exact ⟨Empty, inferInstance, fun _ => true, f, by simp [count], by simp [count],
    fun _ h => (Nat.not_lt_zero _ h).elim, by simp [he], fun v _ => by simp [he]⟩

theorem Attains.copies (h : Attains C a b p L) (r : ℕ) :
    Attains C (r*a) (r*b) (r*p) (L^r) := by
  induction r with
  | zero => simpa using (empty (C := C))
  | succ r ih => simpa only [Nat.succ_mul, pow_succ] using ih.mul h

def solo (f : Point →ₗ[ℤ] ℤ) : Form Unit :=
  MultilinearMap.ofSubsingleton (RingHom.id ℤ) Point ℤ () f

theorem solo_apply (f : Point →ₗ[ℤ] ℤ) (v : Unit → Point) : solo f v = f (v ()) := rfl

def fst : Form Unit := solo (LinearMap.fst ℤ ℤ ℤ)
def snd : Form Unit := solo (LinearMap.snd ℤ ℤ ℤ)

theorem first (v : Unit → Point) : fst v = (v ()).1 := rfl
theorem second (v : Unit → Point) : snd v = (v ()).2 := rfl

theorem idle (C : Bool → Point) (tag : Bool) :
    Attains C (if tag then 1 else 0) (if tag then 0 else 1) 0 1 := by
  refine ⟨Unit, inferInstance, fun _ => tag, snd, ?_, ?_,
    fun _ h => (Nat.not_lt_zero _ h).elim, by rw [second]; decide, ?_⟩
  · cases tag <;> simp [count]
  · cases tag <;> simp [count]
  · intro v hv
    rw [second]
    rcases hv () with h | h <;> simp [h, unit, side]

def adjacent (m n : ℕ) (tag : Bool) : Point := cheap (scale m n tag)

theorem active (m n : ℕ) (tag : Bool) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Attains (adjacent m n) (if tag then 1 else 0) (if tag then 0 else 1) 1 (if tag then m else n) := by
  let f := scale m n tag • snd - fst
  have eq (v) : f v = scale m n tag * (v ()).2 - (v ()).1 := by
    simp [f, first, second]
  refine ⟨Unit, inferInstance, fun _ => tag, f, ?_, ?_, ?_, ?_, ?_⟩
  · cases tag <;> simp [count]
  · cases tag <;> simp [count]
  · intro v hv
    unfold adjacent at hv
    have same : v () = cheap (scale m n tag) := by
      by_contra h
      simp [changed, h] at hv
    simp [eq, same, cheap]
  · cases tag <;> simp [eq, scale, unit] <;> omega
  · intro v hv
    rw [eq]
    rcases hv () with h | h <;> cases tag <;> simp [h, unit, side, scale, hm, hn]


/-- The determinant correction has coefficients bounded by one, for every m. -/
theorem mixed (m : ℕ) : Attains (adjacent m (m+1)) 1 1 1 1 := by
  let t : Unit ⊕ Unit → Bool := Sum.elim (fun _ => true) (fun _ => false)
  let f := join fst snd - join snd fst + join snd snd
  have eq (v) : f v =
      (v (.inl ())).1 * (v (.inr ())).2 - (v (.inl ())).2 * (v (.inr ())).1 +
      (v (.inl ())).2 * (v (.inr ())).2 := by simp [f, join_apply, first, second]
  refine ⟨Unit ⊕ Unit, inferInstance, t, f, ?_, ?_, ?_, ?_, ?_⟩
  · unfold count
    rw [Fintype.sum_sum_type]
    simp [t]
  · unfold count
    rw [Fintype.sum_sum_type]
    simp [t]
  · intro v hv
    unfold adjacent at hv
    have same (i) : v i = cheap (scale m (m+1) (t i)) := by
      by_contra h
      have one : 1 ≤ changed (fun i => cheap (scale m (m+1) (t i))) v := by
        unfold changed
        convert single_le_sum (f := fun i =>
          if v i = cheap (scale m (m+1) (t i)) then 0 else (1 : ℕ))
          (fun _ _ => Nat.zero_le _) (mem_univ i) using 1
        simp [h]
      exact one.not_gt hv
    rw [eq, same, same (.inr ())]
    simp [t, scale, cheap]
  · simp [eq, unit]
  · intro v hv
    rw [eq]
    rcases hv (.inl ()) with h | h <;> rcases hv (.inr ()) with g | g <;>
      simp [h, g, unit, side]

theorem build {m n a b p : ℕ}
    (l1 : Attains C 1 0 1 m) (l2 : Attains C 0 1 1 n)
    (pairing : Attains C 1 1 1 1) (hp : p ≤ a + b) :
    Attains C a b p (minimum m n a b p) := by
  let i := p-b
  let j := p-a
  let k := p-i-j
  let x := a-i-k
  let y := b-j-k
  have f0 : Attains C i 0 i (m^i) := by
    simpa using l1.copies i
  have g0 : Attains C 0 j j (n^j) := by
    simpa using l2.copies j
  have pair : Attains C k k k 1 := by simpa using pairing.copies k
  have l : Attains C x 0 0 1 := by simpa using (idle C true).copies x
  have r : Attains C 0 y 0 1 := by simpa using (idle C false).copies y
  have whole := (((f0.mul g0).mul pair).mul l).mul r
  simp only [Nat.add_zero, Nat.zero_add, Nat.mul_one] at whole
  have ha : i+k+x = a := by omega
  have hb : j+k+y = b := by omega
  have htotal : i+j+k = p := by omega
  rw [ha, hb, htotal] at whole
  exact whole

theorem sharp {m a b p : ℕ} (hm : 1 ≤ m) (hp : p ≤ a + b) :
    Attains (adjacent m (m+1)) a b p (minimum m (m+1) a b p) :=
  build (active m (m+1) true hm (by omega)) (active m (m+1) false hm (by omega))
    (mixed m) hp

end V88.Slope
