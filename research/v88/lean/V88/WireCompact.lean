import V88.WireGap

/-! Compactness upgrades a moving, relatively accurate two-wire choice
to one exact choice at every radius. No mixing hypothesis is used. -/
namespace V88.Shift
open Set
noncomputable section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {d : X → Cost} {s : ℝ}

def Sublinear (d : X → Cost) (s : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℝ, ∃ R : ℝ, M < R ∧
       ∃ x : X, loss (d x) s R (0,0) < ε*R

def Moves (d : X → Cost) (s : ℝ) :=
  ∀ x : X, ∀ a : Point, ∀ r : ℝ, 0 < r →
    ∃ y : X, loss (d y) s r (0,0) ≤ loss (d x) s r a

theorem atRadius (hs : 0 < s) (h : ∀ x, Cap (d x) s)
    (mv : Moves d s) (test : Sublinear d s) {r : ℝ} (hr : 0 < r)
    (hc : Continuous (fun x => loss (d x) s r (0,0))) :
    ∃ y : X, loss (d y) s r (0,0) = 0 := by
  obtain ⟨_,_,x,_⟩ := test 1 one_pos 0
  obtain ⟨y,_,best⟩ := isCompact_univ.exists_isMinOn ⟨x,mem_univ x⟩ hc.continuousOn
  refine ⟨y,le_antisymm ?_ ((h y).zero_le hr.le _)⟩
  by_contra! e
  let E := loss (d y) s r (0,0)
  let g := gap s (E/r)
  have gp : 0 < g := gap_pos hs (div_pos e hr)
  obtain ⟨R,hR,z,hz⟩ := test (g/2) (by positivity) (E/(g/2))
  have p := (div_lt_iff₀ (by positivity : 0 < g/2)).mp hR
  have q : 0 < R := lt_trans (div_pos e (by positivity)) hR
  have v : loss (d z) s R (0,0)+E < g*R := by linarith only [hz,p]
  obtain ⟨a,ha⟩ := translate (h z) hs hr q e v
  obtain ⟨u,hu⟩ := mv z a r hr
  exact ha.not_ge ((isMinOn_iff.mp best u (mem_univ u)).trans hu)

theorem sublinear_iff (hs : 0 < s) (h : ∀ x, Cap (d x) s)
    (mv : Moves d s)
    (hc : ∀ r : ℝ, 0 < r → Continuous (fun x => loss (d x) s r (0,0))) :
    Sublinear d s ↔ ∃ x : X, ∀ R : ℝ, 0 < R → loss (d x) s R (0,0) = 0 := by
  constructor
  · intro test
    let T (n : ℕ) := {x : X | loss (d x) s (n+1) (0,0) = 0}
    have closed (n) : IsClosed (T n) :=
      isClosed_eq (hc (n+1) (by positivity)) continuous_const
    have ne (n) : (T n).Nonempty :=
      atRadius hs h mv test (by positivity) (hc (n+1) (by positivity))
    have get {n : ℕ} {R : ℝ} (p : 0 < R) (u : R ≤ n+1)
        {x : X} (hx : x ∈ T n) : loss (d x) s R (0,0) = 0 :=
      le_antisymm ((h x).mono u _ |>.trans_eq hx) ((h x).zero_le p.le _)
    have down : Directed (· ⊇ ·) T := by
      intro i j
      refine ⟨max i j,fun _ hx => get (by positivity) ?_ hx,
        fun _ hx => get (by positivity) ?_ hx⟩
      · exact add_le_add_left (by exact_mod_cast le_max_left i j) _
      · exact add_le_add_left (by exact_mod_cast le_max_right i j) _
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      T down ne (fun i => (closed i).isCompact) closed
    refine ⟨x,fun R p => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_gt R
    exact get p (by linarith : R ≤ (n:ℝ)+1) (mem_iInter.mp hx n)
  · rintro ⟨x,hx⟩ ε e M
    obtain ⟨R,u⟩ := exists_gt (max M 0)
    have t := (max_lt_iff.mp u).2
    exact ⟨R,(max_lt_iff.mp u).1,x,(hx R t).trans_lt (mul_pos e t)⟩

end
end V88.Shift
