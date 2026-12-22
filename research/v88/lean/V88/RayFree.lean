import V88.RayProduct

/-! A sequence may use a different supply at each length. A single
fixed supply with arbitrarily small overhead gives the stated order. -/
namespace V88.Stable
open V88.Stable.Tree
noncomputable section

def copies {ι : Type*} (i : ι) : ℕ → Tree ι
  | 0 => atom i
  | n+1 => tensor (atom i) (copies i n)

theorem powers {ι : Type*} (f : ι → ℝ) (i : ι) (n : ℕ) :
    val f (copies i n) = (n+1:ℝ)*f i ∧ size f (copies i n) = n+1 := by
  induction n with
  | zero => simp [copies,val,size,charge]
  | succ n ih =>
    unfold size at *
    simp only [copies,val,charge,Nat.cast_succ,ih.1,ih.2]
    constructor <;> ring

variable {ι : Type*} [Finite ι] {f : ι → ℝ} {p : ℝ → ι → ℝ}

theorem order (lim : ∀ i, Filter.Tendsto (fun r => p r i) Filter.atTop (nhds (f i)))
    (i : ι) {W h : ℝ} (pos : 0 ≤ W)
    (supply : ∀ ε : ℝ, 0 < ε → ∀ c : ℝ, 0 < c → ∀ N : ℕ,
      ∃ n : ℕ, N ≤ n ∧ ∃ y b : ℝ, y ≤ (h+ε)*(n+1) ∧ c*(n+1) ≤ b ∧
        Test f p (copies i n) W y b) : f i ≤ h := by
  by_contra! hlt
  let ε := (f i-h)/3
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨c,hc,N,work⟩ := stable lim W he
  obtain ⟨n,hn,y,b,low,hi,test⟩ := supply ε he c hc N
  obtain ⟨v,z⟩ := powers f i n
  have le := work (n+1) (by omega) _ W y b pos le_rfl
    (by simpa using hi) (by simp [z]) test
  rw [v,Nat.cast_succ] at le
  have bad : h+2*ε < f i := by unfold ε; linarith
  linarith [mul_lt_mul_of_pos_right bad (by positivity : 0 < (n+1:ℝ))]

end
end V88.Stable
