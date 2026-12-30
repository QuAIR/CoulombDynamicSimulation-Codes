module

public import CoulombDynamics.Partition.MarkedTree
public import CoulombDynamics.Partition.MacroController

/-!
# The label reader uses the original packed numerical stack

The returned instruction and the cursor update both agree with gate
access. The backtrace uses the same saved levels, numerical slots, and
wire offsets. The equality is valid for every reachable cursor.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Window.Driver.LocalLabels

open Execution Macro ColorWord CoulombDynamics.Uniform
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {N Q P H m g w S z k : ℕ} {leaf : Overhead}
  {C : Driver leaf N Q P H m g w} (a : C.LocalLabels z) (u : Overhead)

def labelledReturn (hS : 0 < S) (B : ℕ) (l : List Macro.Frame) :
    Stream.Cursor.Dispatch (Tagged (Registers u H S w m g) z) :=
  (Macro.returnLabels a.panel B l).map (Note.recover (.inl (⟨0,hS⟩,.inl (.inl ()))))

theorem ask_stack (hS : 0 < S) (hs : S ≤ 2*N) (hv : budget leaf H ≤ u H)
    (B : ℕ) (rev : Bool) (k : ℕ) :
    (a.paired u hS hs hv).port.ask B rev k =
      a.labelledReturn u hS B
        (descendPath C.fixed B (treeDepth Q N) ⟨start S w m g,rev,k⟩) := by
  rw [← C.boundedPath_eq u hS hs hv]
  rfl

def readPacked (hS : 0 < S) (k : ℕ) : Stream.Cursor.Dispatch (Tagged (Registers u H S w m g) z) :=
  a.labelledReturn u hS (Walk.radix S (u H))
    ((C.finitePath u S 0 (Walk.radix S (u H)) false k).map Macro.decompress)

theorem readPacked_eq (hS : 0 < S) (hs : S ≤ 2*N) (hv : budget leaf H ≤ u H)
    (hk : k < 2^Walk.cursorBits S (u H) (u H)) :
    a.readPacked u hS k = (a.paired u hS hs hv).port.ask (Walk.radix S (u H)) false k := by
  obtain ⟨_,hf⟩ := C.stack_safe u hS hs hv k
  have he : (C.compressedStack u S k).map Macro.decompress = C.stack u S k := by
    rw [compressedStack,List.map_map]
    exact Eq.trans (List.map_congr_left (g:=id) (fun f h => C.frame_word u (hf f h) hs hk))
      (List.map_id _)
  rw [readPacked,C.finitePath_eq u hS hs hv,ask_stack]
  exact congrArg (a.labelledReturn u hS (Walk.radix S (u H))) he

theorem same_gate (hS : 0 < S) (hs : S ≤ 2*N) (hv : budget leaf H ≤ u H)
    (hk : k < 2^Walk.cursorBits S (u H) (u H)) :
    (a.readPacked u hS k).map Tagged.gate = C.issue u S k := by
  rw [a.readPacked_eq u hS hs hv hk,Marked.ask_eq,C.walk_issue u hS hs hv]
  rfl

theorem same_access (hS : 0 < S) (hs : S ≤ 2*N) (hv : budget leaf H ≤ u H)
    (hk : k < 2^Walk.cursorBits S (u H) (u H)) :
    (a.readPacked u hS k).access = (C.issue u S k).access ∧
    (a.readPacked u hS k).bank = (C.issue u S k).bank := by
  rw [← a.same_gate u hS hs hv hk]
  exact ⟨rfl,rfl⟩

end CoulombDynamics.Partition.Window.Driver.LocalLabels
