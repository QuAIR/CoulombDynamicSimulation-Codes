module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.MacroGuard
public import CoulombDynamics.Partition.MacroTree

/-!
# Sizes and interval containment for every reachable job

The numerical scratch pointer is the endpoint of the input array
followed by the unshared part of the enclosing local workspace. All
recursive destinations are inside the original physical reservation.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Window.Driver

open Execution Macro Schedule ColorWord CoulombDynamics.Uniform
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

variable {N Q P S R w H m g d warm limit : ℕ} {leaf : Overhead}
  (C : Driver leaf N Q P H m g w)

structure Location (N w m g : ℕ) (j : Job) : Prop where
  warm : j.warm ≤ 3
  positive : 0 < j.slots
  capacity : j.slots ≤ 2*N
  separated : j.data + Address.extent (Array j.slots w m g) ≤ j.scratch

def sizeOfJob (d : ℕ) (j : Job) := C.widthAt d j.warm j.slots

def Inside (d limit : ℕ) (j : Job) : Prop :=
  Location N w m g j ∧ j.scratch + C.sizeOfJob d j ≤ limit

theorem childFrame_guard [NeZero S] (hw : S ≤ 2^w) (hr : R ≤ S)
    (ha : warm ≤ 3) (hb : 0 < R) (hc : R ≤ 2*N) (d : ℕ) :
    Macro.Part.Guard (Location N w m g) (C.sizeOfJob d)
      (C.childFrame hw hr warm (C.widthAt d warm R)) := by
  unfold childFrame localPart
  refine (Macro.Part.Guard.atom _ _ _ _).send _ _ _ _ _ _ ?_ ?_
  · exact fun _ _ h => ⟨ha,hb,hc,h⟩
  exact fun _ _ => rfl

theorem nodeFrame_guard (ha : warm ≤ 3) (hS : 0 < S) (hs : S ≤ 2*N) (d : ℕ) :
    Macro.Part.Guard (Location N w m g) (C.sizeOfJob d) (C.nodeFrame d warm hS hs) := by
  let _ : NeZero S := ⟨hS.ne'⟩
  have ha' : warm-1 ≤ 3 := by omega
  have hf := C.childFrame_guard (C.small hs).le (nextF_le Q warm S)
    ha' (nextF_pos C.order_pos warm hS) ((nextF_le Q warm S).trans hs) d
  have hi := C.childFrame_guard (C.small hs).le (nextI_le Q warm S)
    ha' (nextI_pos C.order_pos warm hS) ((nextI_le Q warm S).trans hs) d
  unfold nodeFrame wrapper leaves localPart
  refine (Macro.Part.Guard.atom _ _ _ _).serial ?_
  exact ((Macro.Part.Guard.atom _ _ _ _).bracket (hf.recovery hi _ _ _ _)).allocate _

theorem nodeFrame_need (hd : d+1 ≤ H) (hS : 0 < S) (hs : S ≤ 2*N)
    (he : ¬(warm = 0 ∧ S < Q^3)) :
    (C.nodeFrame d warm hS hs).need = C.widthAt (d+1) warm S := by
  obtain ⟨x,hx⟩ := C.tree_links (Nat.le_of_succ_le hd) (warm-1) (nextF_pos C.order_pos warm hS)
    ((nextF_le Q warm S).trans hs)
  obtain ⟨y,hy⟩ := C.tree_links (Nat.le_of_succ_le hd) (warm-1) (nextI_pos C.order_pos warm hS)
    ((nextI_le Q warm S).trans hs)
  rw [C.width_eq hd warm hS hs,build,ite_eq_right he]
  exact (C.node_links hS hs x y hx hy).need_eq

theorem fixed_inside (hd : d+1 ≤ H) {j : Job} (h : C.Inside (d+1) limit j) (b : Bool) :
    ((C.fixed d j).orient b).Guard (C.Inside d limit) := by
  apply Macro.Plan.Guard.orient
  have hp := h.1.positive
  have hs := h.1.capacity
  rw [fixed,dite_eq_left (And.intro hp hs)]
  split
  · trivial
  rename_i he
  refine (C.nodeFrame_guard h.1.warm hp hs d _ _).mono ?_
  rintro k ⟨a,_,hk⟩
  rw [C.nodeFrame_need hd hp hs he] at hk
  exact ⟨a,hk.trans h.2⟩

theorem fixed_nodes (d : ℕ) (j : Job) (b : Bool) :
    ((C.fixed d j).orient b).nodes ≤ 37 := by
  rw [Macro.Plan.nodes_orient,fixed]
  split
  · split
    · exact Nat.le_of_succ_le_succ (by decide : 2 ≤ 38)
    simp only [nodeFrame,wrapper,childFrame,leaves,localPart,Macro.Part.atom,
      Macro.Part.send,Macro.Part.allocate,Macro.Part.bracket,Macro.Part.recovery,
      Macro.Part.raw,Macro.Part.serial,Macro.Part.finish,Macro.Part.reverse,
      Macro.Plan.nodes,Macro.Plan.nodes_flip]
    decide
  exact Nat.le_of_succ_le_succ (by decide : 2 ≤ 38)

end CoulombDynamics.Partition.Window.Driver
