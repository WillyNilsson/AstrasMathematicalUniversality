import V88.Local

/-!
A finite crossing network under AAC's image tests. The four outer indices
are the endpoints of two wires, the fifth index links two auxiliary slots.
All maps at these slots are local multipliers followed by summing a fibre.
-/

open Tensor TensorClass Partitions Real Finset
open Fintype (card)

noncomputable section

namespace V88.Network

abbrev Quad (X Y : Type) := (X × X) × (Y × Y)

variable {K P V X Y R : Type} [ValuedSeminormedRing K]
    [Fintype V] [Fintype X] [Fintype Y] [Fintype R]

@[instance_reducible] def endpoints (i j k l : V) : Partitions V (Quad X Y) :=
  fun v =>
    { r := fun s t => (i = v → s.1.1 = t.1.1) ∧ (j = v → s.1.2 = t.1.2) ∧
        (k = v → s.2.1 = t.2.1) ∧ (l = v → s.2.2 = t.2.2)
      iseqv := by
        constructor
        · intro a
          exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
        · rintro a b ⟨h,g,u,w⟩
          exact ⟨fun e => (h e).symm, fun e => (g e).symm,
            fun e => (u e).symm, fun e => (w e).symm⟩
        · rintro a b c ⟨h,g,u,w⟩ ⟨h',g',u',w'⟩
          exact ⟨fun e => (h e).trans (h' e), fun e => (g e).trans (g' e),
            fun e => (u e).trans (u' e), fun e => (w e).trans (w' e)⟩ }

@[instance_reducible] def edge (i j : V) (X : Type) : Partitions V X :=
  (⊥ : Partitions (Fin 2) X).push ![i,j]

omit [Fintype V] [Fintype X] in
theorem reads {i j v : V} {s t : X} :
    edge i j X v s t ↔ (i = v → s = t) ∧ (j = v → s = t) := by
  unfold edge
  rw [Partitions.push_apply]
  simp [Fin.forall_fin_two]

@[instance_reducible] def network (i j k l u v : V) (X Y R : Type) : Partitions V (Quad X Y × R) :=
  (((edge i u X).prod (edge j v X)).prod ((edge k u Y).prod (edge l v Y))).prod
    (edge u v R)

theorem net_eq (i j k l u v : V) :
    classOf (network i j k l u v X Y R) (1 : Quad X Y × R → K) =
    ((wire K i u X + wire K j v X) + (wire K k u Y + wire K l v Y)) +
      wire K u v R := by
  apply classOf_congr (Equiv.refl _)
  · intro s
    simp
  · intro a s t
    rfl

def reverseY (s : Quad X Y) : Quad X Y := (s.1, s.2.swap)

theorem reverse_le (i j k l : V) (m : Quad X Y → K) :
    classOf (endpoints i j k l) (m ∘ reverseY) ≤ classOf (endpoints i j l k) m := by
  apply IsSimulatedBy.classOf_le
  have inv : Function.Involutive (reverseY : Quad X Y → _) := fun _ => rfl
  refine IsSimulatedBy.of_injective inv.injective (fun _ _ => rfl)
    (fun s _ _ => ⟨reverseY s, rfl⟩) ?_
  rintro a s _ t _ ⟨h,g,u,w⟩
  exact ⟨h,g,w,u⟩

def diag (s : Quad X Y) : K := by
  classical
  exact if s.1.1 = s.1.2 ∧ s.2.1 = s.2.2 then 1 else 0

theorem wires_le (i j k l : V) :
    wire K i j X + wire K k l Y ≤
      classOf (endpoints i j k l) (diag : Quad X Y → K) := by
  let f (s : X × Y) : Quad X Y := ((s.1,s.1),(s.2,s.2))
  have hf : Function.Injective f := fun a b h =>
    Prod.ext (congrArg (fun q : Quad X Y => q.1.1) h) (congrArg (fun q : Quad X Y => q.2.1) h)
  change classOf ((edge i j X).prod (edge k l Y)) _ ≤ _
  apply IsSimulatedBy.classOf_le
  refine IsSimulatedBy.of_injective hf ?_ ?_ ?_
  · intro s _
    simp [diag, f]
  · rintro ⟨⟨a,b⟩,c,d⟩ supp _
    have eq : a = b ∧ c = d := by
      by_contra hn
      exact (Function.mem_support.1 supp) (by simp [diag, hn])
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨(a,c), rfl⟩
  · rintro a s _ t _ ⟨h,g,u,w⟩
    exact ⟨reads.2 ⟨h,g⟩,reads.2 ⟨u,w⟩⟩

def evaluate (L M : X → Y → R → K) (s : Quad X Y) : K :=
  ∑ r, L s.1.1 s.2.1 r * M s.1.2 s.2.2 r

theorem contract [Nonempty V] (F : Functional K P) (y : V → P) (i j k l u v : V)
    (L M : X → Y → R → K) (hL : ∀ a b c, abv K (L a b c) ≤ 1)
    (hM : ∀ a b c, abv K (M a b c) ≤ 1) :
    F.comap y (classOf (endpoints i j k l) (evaluate L M)) ≤
      F.comap y (((wire K i u X + wire K j v X) + (wire K k u Y + wire K l v Y)) +
        wire K u v R) := by
  classical
  let D := network i j k l u v X Y R
  let f (s : Quad X Y × R) := L s.1.1.1 s.1.2.1 s.2
  let g (s : Quad X Y × R) := M s.1.1.2 s.1.2.2 s.2
  have hf : ∀ s t, D u s t → f s = f t := by
    rintro s t ⟨⟨⟨a,_⟩,⟨b,_⟩⟩,c⟩
    unfold f
    rw [(reads.1 a).2 rfl, (reads.1 b).2 rfl, (reads.1 c).1 rfl]
  have hg : ∀ s t, D v s t → g s = g t := by
    rintro s t ⟨⟨⟨_,a⟩,⟨_,b⟩⟩,c⟩
    unfold g
    rw [(reads.1 a).2 rfl, (reads.1 b).2 rfl, (reads.1 c).2 rfl]
  rw [← net_eq]
  have sim : IsSimulatedBy (endpoints i j k l) (evaluate L M) D
      (fun s => f s * (g s * (1 : Quad X Y × R → K) s)) := by
    refine IsSimulatedBy.of_sum_fiber Prod.fst ?_ ?_
    · intro s
      rw [sum_filter, Fintype.sum_prod_type]
      rw [sum_eq_single_of_mem s (mem_univ _)]
      · simp [evaluate, f, g]
      · intro t _ h
        simp [h]
    · rintro a s _ t _ ⟨⟨⟨h,h'⟩,⟨j,j'⟩⟩,_⟩
      exact ⟨(reads.1 h).1,(reads.1 h').1,(reads.1 j).1,(reads.1 j').1⟩
  exact ((F.comap y).isAsympMonotone.monotone sim.classOf_le).trans
    ((Local.multiply F y u f (fun _ => hL _ _ _) hf).trans
      (Local.multiply F y v g (fun _ => hM _ _ _) hg))

end V88.Network
