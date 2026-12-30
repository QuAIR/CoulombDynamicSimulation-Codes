module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.MacroOutput
public import CoulombDynamics.Uniform.Stream.Mapped
public import Mathlib.Data.List.Fold

/-!
# The actual program, reconstructed from individual accesses

The numerical interface verifies at most two positions. A single packed
cursor drives the consumer; the full list is just one possible consumer.
The register ordering used by the program proof is never an input.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition

open Execution Macro CoulombDynamics.Uniform Stream.Cursor
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

namespace Macro

variable {D α β : Type}

def restore (D : Type) [Address D] (l : Line) : Option (Gate D) :=
  if h : (∀ i, l.ports i < Address.extent D) ∧
      (∀ i j, l.ports i = l.ports j → i = j) then
    some ⟨l.token,
      ⟨fun i => Address.key.symm ⟨l.ports i,h.1 i⟩,by
        intro i j e
        exact h.2 i j (congrArg Fin.val (Address.key.symm.injective e))⟩⟩
  else none

theorem restore_stamp [Address D] (x : Gate D) : restore D (stamp address x) = some x := by
  rcases x with ⟨t,e⟩
  let l := stamp address (Gate.mk t e)
  have h : (∀ i, l.ports i < Address.extent D) ∧
      (∀ i j, l.ports i = l.ports j → i = j) :=
    ⟨fun i => (Address.key (e i)).isLt,
      fun _ _ he => e.injective (address_injective D he)⟩
  change restore D l = some (Gate.mk t e)
  rw [restore,dite_eq_left h]
  apply congrArg some
  apply congrArg (Gate.mk t)
  apply Function.Embedding.ext
  intro i
  exact Address.key.symm_apply_apply (e i)

def unpack (D : Type) [Address D] (a : Dispatch Line) : Dispatch (Gate D) :=
  ⟨a.out.bind (restore D),a.bank,a.nodes,a.probes,a.scans⟩

theorem unpack_stamp [Address D] (a : Dispatch (Gate D)) :
    unpack D (a.map (stamp address)) = a := by
  rcases a with ⟨_|x,b,n,p,s⟩
  · rfl
  simp [unpack,Dispatch.map,restore_stamp]

def pump (next : ℕ → Dispatch α) (consume : β → α → β) : ℕ → ℕ → β → β × ℕ
  | 0, k, b => (b,k)
  | j+1, k, b =>
    if k = 0 then (b,0) else
    let x := next k
    pump next consume j x.bank (push consume b x.out)

theorem pump_dispatch (s : Stream α) (B : ℕ) (consume : β → α → β)
    (j k : ℕ) (b : β) :
    pump (dispatch B s) consume j k b = drive B s consume j k b := by
  induction j generalizing k b with
  | zero => rfl
  | succ j ih => simp only [pump,drive,ih]

end Macro

namespace Window.Driver

open ColorWord Walk
open scoped Classical

variable {N Q P S w H m g : ℕ} {leaf : Overhead} {β : Type}
  (C : Driver leaf N Q P H m g w) (u : Overhead)

/-- Decode one gate or return an idle event. The location of the next
instruction is the `bank` field of the result. -/
def issue (S k : ℕ) : Stream.Cursor.Dispatch (Gate (Registers u H S w m g)) :=
  unpack _ (C.readAt (radix S (u H)) S k)

def run (S : ℕ) (consume : β → Gate (Registers u H S w m g) → β) (j : ℕ) (b : β) :=
  pump (C.issue u S) consume j 1 b

def resolve (S : ℕ) : Program (Registers u H S w m g) :=
  (C.run u S (flip List.cons) (fuel S (u H)) []).1.reverse

variable {C u} {p : Program (Registers u H S w m g)}
  {x : Walk S (u H) (u H) p}

theorem issue_eq (h : C.listing S = x.code.map (stamp address)) :
    C.issue u S = dispatch (radix S (u H)) x.code := by
  funext k
  rw [issue,readAt_eq,h,dispatch_map,unpack_stamp]

theorem run_eq (h : C.issue u S = dispatch (radix S (u H)) x.code)
    (consume : β → Gate (Registers u H S w m g) → β) (j : ℕ) (b : β) :
    C.run u S consume j b = x.feed consume j b := by
  rw [run,h,pump_dispatch]
  rfl

theorem resolve_eq (h : C.issue u S = dispatch (radix S (u H)) x.code) :
    C.resolve u S = p := by
  rw [resolve,run_eq h,x.feed_eq]
  simp [List.foldl_cons_nil]

theorem resolve_physical (C : Driver leaf N Q P H m g w) (u : Overhead)
    (hS : 0 < S) (hs : S ≤ 2*N) (hv : budget leaf H ≤ u H) :
    (∃ j : (C.bank hS hs).Aux ↪ Extra u H S, C.resolve u S =
      Program.onWires (Procedure.wires j) (C.bank hS hs).program) ∧
    (∃ x : Walk S (u H) (u H) (C.resolve u S),
      C.issue u S = dispatch (radix S (u H)) x.code) := by
  obtain ⟨j,v,hv⟩ := C.placed hS hs hv
  have e := issue_eq hv
  have hp := resolve_eq e
  refine ⟨⟨j,hp⟩,?_⟩
  rw [hp]
  exact ⟨v,e⟩

end Window.Driver
end CoulombDynamics.Partition
