module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.MacroTree

/-!
# Physical wire numbers of the top-level printer

A proof-only embedding chooses the chronological numbering of temporary
registers. The numerical printer computes this numbering by addition.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition

open Execution Macro CoulombDynamics.Uniform
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

namespace Macro

def address {D : Type} [Address D] (x : D) : ℕ := (Address.key x).val

theorem address_injective (D : Type) [Address D] :
    Function.Injective (address (D:=D)) :=
  fun _ _ h => Address.key.injective (Fin.ext h)

def spread {X : Type} {n m : ℕ} (u : X ≃ Fin n) (h : n ≤ m) : X ↪ Fin m :=
  u.toEmbedding.trans (Fin.castLEEmb h)

theorem spread_side (D : Type) [Address D] {X : Type} {n m : ℕ} (u : X ≃ Fin n) (h : n ≤ m) :
    address ∘ Procedure.wires (D:=D) (spread u h) =
      side (base Address.key 0) (Address.extent D) u := by
  funext x
  cases x with
  | inl d => exact (Nat.zero_add _).symm
  | inr z => rfl

end Macro

namespace Window.Driver

open ColorWord

variable {N Q P S w H m g : ℕ} {leaf u : Overhead}
  (C : Driver leaf N Q P H m g w)

def start (S w m g : ℕ) : Job := ⟨3,S,0,Address.extent (Array S w m g)⟩

def listing (S : ℕ) : Stream Line :=
  Macro.tree C.fixed (treeDepth Q N) (start S w m g)

def readAt (B S k : ℕ) :=
  C.access B (treeDepth Q N) (start S w m g) false k

theorem readAt_eq (B S k : ℕ) :
    C.readAt B S k = Stream.Cursor.dispatch B (C.listing S) k := by
  rw [readAt,access,single_eq]
  rfl

theorem placed (hS : 0 < S) (hs : S ≤ 2*N) (hv : budget leaf H ≤ u H) :
    ∃ j : (C.bank hS hs).Aux ↪ Extra u H S,
    ∃ x : Walk S (u H) (u H) (Program.onWires (Procedure.wires j) (C.bank hS hs).program),
      C.listing S = x.code.map (stamp address) := by
  have hd := (treeDepth_le C.order_pos C.room.log).trans C.room.Qle
  obtain ⟨x,z,hz⟩ := C.tree_links hd 3 hS hs
  have hc := (C.top_volume S).trans (Nat.mul_le_mul_left _ hv)
  have hw : C.widthAt (treeDepth Q N) 3 S ≤ S * u H :=
    (C.width_eq hd 3 hS hs).le.trans (x.fits.memory.trans hc)
  let j := spread z hw
  let y := (x.trace.asWalk (C.top_stack.trans hv)
    (hc.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))).onWires (Procedure.wires j)
  refine ⟨j,y,?_⟩
  change C.listing S =
    (x.trace.code.map (Gate.map (Procedure.wires (spread z hw)))).map (stamp address)
  rw [stamp_on,spread_side]
  exact hz _ _

end Window.Driver
end CoulombDynamics.Partition
