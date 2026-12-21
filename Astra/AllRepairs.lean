module

public import Astra.CarryPrice
public import Astra.TailFloor

/-!
# Sharp first-order length of a single-class repair at every power of four

Choose a smaller Gray coloring close to the square root of the desired
side. Scale it by a binary field, then use it to repair the main core.
All bounds in this file are independent of any asymptotic sieve.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Filter Topology
open scoped Classical
noncomputable section

variable {i j v m l : ℕ}

theorem coreSide (j : ℕ) : prepBase j = (2^(j+1))^2 := by
  rw [prepBase,←pow_mul,show 2*j+2=(j+1)*2 by omega]

theorem repairByPartition (h : PartitionSize (l+1) (2^(j+1))) :
    ClassCover (prepBase j) (prepBase j+l) ∧ PartitionSize (prepBase j+l) (prepBase j) := by
  obtain ⟨Y,_,col,count⟩ := h
  have size : Fintype.card (Word (2*j+1)) ≤ Fintype.card Y := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2 by decide)
    rw [wordCard,count,←pow_succ',←coreSide,prepBase]
  obtain ⟨cov,p⟩ := (col.map size).nest le_rfl
  exact ⟨cov,seedSize p⟩

theorem repairByScale (p : PartitionSize m (prepBase i)) (mp : 0 < m)
    (vp : 0 < v) (fit : m ≤ 2^v) (ex : 2*i+2+v=j+1) :
    ClassCover (prepBase j) (prepBase j+(m*2^v-1)) ∧
      PartitionSize (prepBase j+(m*2^v-1)) (prepBase j) := by
  apply repairByPartition
  rw [Nat.sub_add_cancel (by positivity : 0 < m*2^v),←ex,pow_add]
  exact (binarySupply v).buy p (powerSlopes Nat.prime_two vp fit) le_rfl le_rfl

theorem scaledRepair (large : 4*i+4 ≤ j) :
    ∃ l ∈ tailsFor (prepBase j), (l+1)*2^i ≤ 2^(j+1)*(2^i+1) ∧
      PartitionSize (prepBase j+l) (prepBase j) := by
  let m := prepLength i-1
  let v := j-(2*i+1)
  have ex : 2*i+2+v=j+1 := by unfold v;omega
  have mp : 0 < m := by
    have e : 0 < 3*2^i := by positivity
    have f : 0 < prepBase i := by unfold prepBase;positivity
    unfold m prepLength
    omega
  have e : prepBase i = 4*(2^i)^2 := by
    rw [coreSide,pow_succ' 2 i,mul_pow];ring
  have up : m ≤ prepBase i+3*2^i := Nat.sub_le _ _
  have fit : m ≤ 2^v := by
    have d : 2^i ≤ (2^i)^2 := Nat.le_self_pow (by decide) _
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by unfold v;omega : 2*i+3 ≤ v))
    rw [pow_succ',←show prepBase i=2^(2*i+2) from rfl]
    linarith only [up,e,d,Nat.zero_le (2^i)]
  obtain ⟨cov,col⟩ := repairByScale (seedSize (recursiveColors i).2) mp (by omega) fit ex
  refine ⟨_,tailHit cov rfl,?_,col⟩
  rw [Nat.sub_add_cancel (by positivity : 0 < m*2^v),←ex,pow_add,←show prepBase i=2^(2*i+2) from rfl]
  linarith only [Nat.mul_le_mul_right (2^v*2^i) up,congrArg (fun x => x*2^v) e,
    Nat.zero_le ((2^i)^2*2^v)]

theorem minTailDyadic (large : 4*i+4 ≤ j) :
    2^(j+1)+1 ≤ minTail (prepBase j) ∧
      (minTail (prepBase j)+1)*2^i ≤ 2^(j+1)*(2^i+1) := by
  obtain ⟨l,hit,up,_⟩ := scaledRepair large
  have e : 4 ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 2 ≤ j+1)
  exact ⟨tailFloor ⟨_,hit⟩ (coreSide j).ge e,
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.sInf_le hit) 1)).trans up⟩

/-- The extra repair cost above the side is at most four times the side to the 3/4. -/
theorem minTailError (large : 4 ≤ j) :
    (minTail (prepBase j)+1-2^(j+1))^4 ≤ 256*(2^(j+1))^3 := by
  let i := (j-4)/4
  have fit : 4*i+4 ≤ j := by unfold i;omega
  obtain ⟨floor,bound⟩ := minTailDyadic fit
  let Q := 2^(j+1)
  let d := minTail (prepBase j)+1-Q
  have e : d+Q = minTail (prepBase j)+1 := by unfold d Q;omega
  rw [←e] at bound
  have h : d*2^i ≤ Q := by unfold Q at *;linarith only [bound]
  have low : Q ≤ 256*(2^i)^4 := by
    rw [show (256:ℕ)=2^8 by decide,←pow_mul,←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold i
    omega
  change d^4 ≤ 256*Q^3
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2^i)^4 by positivity)
  linarith only [Nat.pow_le_pow_left h 4,Nat.mul_le_mul_left (Q^3) low]

theorem minTailAll :
    Tendsto (fun j => (minTail (prepBase j):ℝ)/2^(j+1)) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    filter_upwards [eventually_ge_atTop (4:ℕ)] with j hj
    have low := (minTailDyadic (i:=0) hj).1
    apply ha.trans_le
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (show 2^(j+1) ≤ minTail (prepBase j) by omega)
  intro b hb
  have lim : Tendsto (fun i : ℕ => 1 + (1:ℝ)/2^i) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_div_atTop 1)
  obtain ⟨i,hi⟩ := (lim.eventually (gt_mem_nhds hb)).exists
  filter_upwards [eventually_ge_atTop (4*i+4)] with j hj
  apply lt_of_le_of_lt _ hi
  have e := (minTailDyadic hj).2
  have x : (minTail (prepBase j):ℝ)*2^i ≤ 2^(j+1)*(2^i+1) := by
    exact_mod_cast (Nat.mul_le_mul_right (2^i) (Nat.le_succ _)).trans e
  change _ ≤ 1 + (1:ℝ)/2^i
  rw [div_le_iff₀ (by positivity)]
  field_simp
  linarith only [x]

end
end Astra.Hamming
