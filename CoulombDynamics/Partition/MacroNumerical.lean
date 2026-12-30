module

public import CoulombDynamics.Partition.MacroSelections
public import CoulombDynamics.Partition.MacroWords

/-!
# Producing the packed call stack directly

One tuple of six finite words and one direction bit is written on each
level. No unpacked path needs to be stored beside the numerical stack.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition

open Execution Macro ColorWord CoulombDynamics.Uniform
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

namespace Macro.Selector

def pack (cmd : ℕ → Job → Selector) (B b : ℕ) : ℕ → Ticket → List (Packet b)
  | 0, _ => []
  | d+1, t =>
    compress b ⟨d,t⟩ :: match ((cmd d t.job).turn t.rev).next B t.pc with
      | none => []
      | some w => pack cmd B b d w

theorem pack_eq (cmd : ℕ → Job → Selector) (B b d : ℕ) (t : Ticket) :
    pack cmd B b d t = (path cmd B d t).map (compress b) := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    rw [pack,path,List.map_cons]
    cases ((cmd d t.job).turn t.rev).next B t.pc with
    | none => rfl
    | some t' => exact congrArg (List.cons _) (ih t')

end Macro.Selector

namespace Window.Driver

variable {N Q P H m g w : ℕ} {leaf : Overhead}
    (C : Driver leaf N Q P H m g w) (u : Overhead)

def numericStack (S k : ℕ) : List (Macro.Packet (wordBits u H)) :=
  Selector.pack C.selector (Walk.radix S (u H)) (wordBits u H) (treeDepth Q N)
    ⟨start S w m g,false,k⟩

theorem numericStack_eq (S k : ℕ) : C.numericStack u S k = C.compressedStack u S k := by
  rw [numericStack,Selector.pack_eq,C.select_path]
  rfl

theorem numericStack_same (D : Driver leaf N Q P H m g w) :
    C.numericStack u = D.numericStack u := by
  funext S k
  rw [numericStack,numericStack,C.selector_same D]

theorem count_eq (d : ℕ) (j : Job) (rev : Bool) :
    ((C.selector d j).turn rev).count = ((C.fixed d j).orient rev).nodes := by
  rw [selector_eq,← Selector.shape_turn,Selector.shape_count]

end Window.Driver
end CoulombDynamics.Partition