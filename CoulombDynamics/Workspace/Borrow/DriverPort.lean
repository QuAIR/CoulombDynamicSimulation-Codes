module

public import CoulombDynamics.Workspace.Borrow.DriverWalk
public import CoulombDynamics.Uniform.Stream.PortRun

/-!
# Window accesses as single calls from an enclosing program

A reverse numerical access returns the adjoint instruction, whereas a
reverse stream access only reverses the ordering. One additional local
adjoint restores the original instruction in this case.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Partition.Window.Driver

open Execution Macro ColorWord CoulombDynamics.Uniform Stream.Cursor
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {N Q P S w H m g : ℕ} {leaf : Overhead} {W : Type}
    (C : Driver leaf N Q P H m g w) (u : Overhead)

theorem dispatch_restore (s : Stream (Gate W)) (B k : ℕ) :
    (dispatch B (s.map Gate.inverse) k).map Gate.inverse = dispatch B s k := by
  have he : Gate.inverse ∘ (Gate.inverse (W:=W)) = id := by
    funext x
    rcases x with ⟨⟨n,h,M,hu⟩,f⟩
    simp [Gate.inverse,Token.inverse]
  rw [← dispatch_map,twice_map,he,map_self]

def port (hS : 0 < S) (hs : S ≤ 2*N) (hv : budget leaf H ≤ u H) :
    Stream.Port (C.walk u hS hs hv).code where
  ask B rev k :=
    let a := unpack (Registers u H S w m g)
      (C.access B (treeDepth Q N) (start S w m g) rev k)
    if rev then a.map Gate.inverse else a
  correct B rev k := by
    rw [C.walk_dispatch u hS hs hv]
    cases rev
    · rfl
    exact dispatch_restore _ _ _

end CoulombDynamics.Partition.Window.Driver
