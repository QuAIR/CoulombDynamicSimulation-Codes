module

public import CoulombDynamics.Partition.MacroIssue

/-!
# A typed walk for the numerical window driver

The expanded listing fixes the recursive stream used by consumers of a
window. For every cursor radix and in either direction a single access
is computed by the numerical driver. Valid output lines always restore
to a gate, so the total decoder never uses its fallback on this stream.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Partition.Window.Driver

open Execution Macro ColorWord CoulombDynamics.Uniform Stream.Cursor
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {N Q P S w H m g : ℕ} {leaf : Overhead}
    (C : Driver leaf N Q P H m g w) (u : Overhead)

def fallback {D : Type} (x : D) : Gate D where
  token := ⟨1,Or.inl rfl,1,one_mem _⟩
  wires := ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _⟩

def decodeLine (u : Overhead) (H w m g : ℕ) (hS : 0 < S) (l : Line) :
    Gate (Registers u H S w m g) :=
  (restore _ l).getD (fallback (.inl (⟨0,hS⟩,.inl (.inl ()))))

theorem decode_stamp (hS : 0 < S) :
    decodeLine u H w m g hS ∘ stamp address = id := by
  funext x
  rw [Function.comp_apply,decodeLine,restore_stamp]
  rfl

def typed (hS : 0 < S) : Stream (Gate (Registers u H S w m g)) :=
  (C.listing S).map (decodeLine u H w m g hS)

theorem typed_spec (hS : 0 < S) (hs : S ≤ 2*N) (hv : budget leaf H ≤ u H) :
    let x := C.typed u hS
    x.emit = C.resolve u S ∧ x.Bound (u H) (u H) ((S+1)*u H) ∧
      x.map (stamp address) = C.listing S := by
  obtain ⟨j,y,hy⟩ := C.placed hS hs hv
  have he : C.typed u hS = y.code := by
    rw [typed,hy,twice_map,decode_stamp,map_self]
  dsimp only
  rw [he,resolve_eq (issue_eq hy)]
  exact ⟨y.emit,y.bound,hy.symm⟩

def walk (hS : 0 < S) (hs : S ≤ 2*N) (hv : budget leaf H ≤ u H) :
    Walk S (u H) (u H) (C.resolve u S) :=
  let v := C.typed_spec u hS hs hv
  ⟨C.typed u hS,v.1,v.2.1⟩

theorem walk_dispatch (hS : 0 < S) (hs : S ≤ 2*N) (hv : budget leaf H ≤ u H)
    (B k : ℕ) (rev : Bool) :
    let x := C.walk u hS hs hv
    unpack (Registers u H S w m g)
      (C.access B (treeDepth Q N) (start S w m g) rev k) =
      dispatch B (if rev then x.inverse.code else x.code) k := by
  have he : C.listing S = (C.walk u hS hs hv).code.map (stamp address) :=
    (C.typed_spec u hS hs hv).2.2.symm
  rw [access,single_eq]
  change unpack _ (dispatch B (direction rev (C.listing S)) k) = _
  rw [he,direction]
  cases rev with
  | false => simp only [Bool.false_eq_true,ite_false,dispatch_map,unpack_stamp]
  | true =>
    simp only [ite_true,stamp_adjoint]
    rw [dispatch_map,unpack_stamp]
    rfl

theorem walk_issue (hS : 0 < S) (hs : S ≤ 2*N) (hv : budget leaf H ≤ u H) :
    C.issue u S = dispatch (Walk.radix S (u H)) (C.walk u hS hs hv).code :=
  issue_eq (C.typed_spec u hS hs hv).2.2.symm

end CoulombDynamics.Partition.Window.Driver
