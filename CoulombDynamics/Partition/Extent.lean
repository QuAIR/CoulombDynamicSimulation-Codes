module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.DriverTop
public import CoulombDynamics.Partition.WidthTable

/-!
# Computing the exact scratch extent of a physical tree

The only calls made by the local size query have empty children. The
remaining offsets come from the two addressed cells of the previous
table. No traversal of sibling subtrees is needed for address allocation.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition

open Execution Schedule ColorWord WidthCache
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 640000

namespace Procedure

variable {D X : Type}

def space (p : Procedure D) := Fintype.card p.Aux

theorem space_nil (D : Type) : (nil D).space = 0 := by
  change Fintype.card Empty = 0
  simp

theorem space_serial (p q : Procedure D) : (p.serial q).space = p.space + q.space :=
  Fintype.card_sum

theorem space_placed (j : D ↪ X) (p : Procedure D) : (place j p).space = p.space := rfl

theorem space_bracket (p q : Procedure D) : (p.bracket q).space = p.space + q.space :=
  Fintype.card_sum

theorem space_allocate [Fintype X] [Address X] [DecidableEq X] (p : Procedure (D ⊕ X)) :
    p.allocate.space = Fintype.card X + p.space := Fintype.card_sum

theorem space_quick (c : Program D) : (quick c).space = 0 := by
  change Fintype.card Empty = 0
  simp

theorem space_recovery (a b c d : Program D) (p q : Procedure D) :
    (recovery a b c d p q).space = 2*p.space + q.space := by
  have hf (u : Procedure D) (x : Program D) : (u.finish x).space = u.space := rfl
  have hi : q.reverse.space = q.space := rfl
  simp only [recovery,hf,space_serial,space_quick,hi]
  omega

end Procedure

namespace Window.Driver

open Procedure

variable {N Q P H S m g w d warm : ℕ} {leaf : Overhead}
  (C : Driver leaf N Q P H m g w)

/-- Replace both child programs by empty ones for the local query. -/
def localSpace (warm S : ℕ) :=
  if h : 0 < S ∧ S ≤ 2*N then
    (C.pair warm S h.1 h.2 (Procedure.nil _) (Procedure.nil _)).space
  else 0

theorem pair_space (hS : 0 < S) (hs : S ≤ 2*N)
    (f : Procedure (Array (nextF Q warm S) w m g))
    (i : Procedure (Array (nextI Q warm S) w m g)) :
    (C.pair warm S hS hs f i).space = C.localSpace warm S + 2*f.space + i.space := by
  rw [localSpace,dite_eq_left (And.intro hS hs)]
  simp only [pair,nodeStage,rounds,Dispatch.call,Dispatch.applyCall,Dispatch.kernel,
    space_allocate,space_serial,space_bracket,space_recovery,space_quick,space_placed,space_nil]
  omega

theorem localSpace_le (warm S : ℕ) : C.localSpace warm S ≤ 4*S*rate leaf H := by
  rw [localSpace]
  split
  · rename_i h
    have hF := nextF_pos C.order_pos warm h.1
    have hI := nextI_pos C.order_pos warm h.1
    have hc := (C.combine h.1 h.2 (C.terminal 0 hF) (C.terminal 0 hI)).fits.memory
    refine hc.trans (Nat.mul_le_mul_right _ ?_)
    change S + 2*nextF Q warm S + nextI Q warm S ≤ 4*S
    have := nextF_le Q warm S
    have := nextI_le Q warm S
    omega
  exact Nat.zero_le _

theorem space_eq (d warm S : ℕ) (hS : 0 < S) (hs : S ≤ 2*N) :
    (C.build d warm S hS hs).space = WidthCache.recursive C.localSpace Q d warm S := by
  induction d generalizing warm S with
  | zero => rw [build,space_nil,WidthCache.recursive]
  | succ d ih =>
    rw [build,WidthCache.recursive]
    split
    · exact space_nil _
    rw [pair_space,ih,ih]

/-- An exact local implementation of the extent query for *any* subtree. -/
theorem cached_space (d warm S : ℕ) (hS : 0 < S) (hs : S ≤ 2*N) :
    cached C.localSpace Q S d warm = Fintype.card (C.build d warm S hS hs).Aux := by
  rw [cached_eq _ C.room.Qlo hS,← C.space_eq d warm S hS hs]
  rfl

theorem cached_bank (hS : 0 < S) (hs : S ≤ 2*N) :
    cached C.localSpace Q S (treeDepth Q N) 3 = Fintype.card (C.bank hS hs).Aux :=
  C.cached_space _ _ _ hS hs

end Window.Driver
end CoulombDynamics.Partition
