module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.MacroStack
public import CoulombDynamics.Partition.MacroIssue
public import CoulombDynamics.Partition.MacroLocation

/-!
# Bounded paths from the explicit top-level program

A stack entry contains the level, a four-integer job, one direction
bit and a suffix of the current cursor. No other object is saved.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Window.Driver

open Execution Macro Schedule ColorWord CoulombDynamics.Uniform
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {N Q P S w H m g d limit : ℕ} {leaf : Overhead}
  (C : Driver leaf N Q P H m g w) (u : Overhead)

def rangeLimit (u : Overhead) (H S w m g : ℕ) :=
  Address.extent (Array S w m g) + S * u H

theorem range_eq (u : Overhead) (H S w m g : ℕ) :
    rangeLimit u H S w m g = Address.extent (Registers u H S w m g) := rfl

theorem root_inside (hS : 0 < S) (hs : S ≤ 2*N) (hv : budget leaf H ≤ u H) :
    C.Inside (treeDepth Q N) (rangeLimit u H S w m g) (start S w m g) := by
  have hd := (treeDepth_le C.order_pos C.room.log).trans C.room.Qle
  refine ⟨⟨le_rfl,hS,hs,by simp only [start,Nat.zero_add]; exact le_rfl⟩,?_⟩
  exact Nat.add_le_add_left ((C.width_eq hd 3 hS hs).le.trans
    ((C.top hS hs).fits.memory.trans ((C.top_volume S).trans (Nat.mul_le_mul_left _ hv)))) _

include C in
theorem slots_le (hs : S ≤ 2*N) : S ≤ 2^H :=
  hs.trans (C.room.log.trans (Nat.pow_le_pow_right (by decide) C.room.Qle))

include C in
theorem range_le (S : ℕ) :
    rangeLimit u H S w m g ≤ S * (RatesPoly.record H + u H) := by
  have hrow : Fintype.card (Row w m g) ≤ RatesPoly.record H :=
    Transit.row_le C.room.storage C.modes C.grid
  rw [rangeLimit,Nat.mul_add,← Address.card_eq]
  change Fintype.card (Fin S × Row w m g) + _ ≤ _
  rw [Fintype.card_prod,Fintype.card_fin]
  exact Nat.add_le_add (Nat.mul_le_mul_left S hrow) le_rfl

def portBits (u : Overhead) : Overhead := Overhead.input + (RatesPoly.record + u)

include C in
theorem port_range (hs : S ≤ 2*N) :
    rangeLimit u H S w m g < 2^(portBits u H) := by
  refine (C.range_le u S).trans_lt ?_
  change _ < 2^(H+(RatesPoly.record H+u H))
  rw [pow_add]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (C.slots_le hs))
    (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (Nat.two_pow_pos _))

def FrameSafe (limit k : ℕ) (f : Macro.Frame) : Prop :=
  (f.level+1 ≤ H) ∧ C.Inside (f.level+1) limit f.request.job ∧ f.request.pc ≤ k

theorem path_safe (B k : ℕ) (hd : d ≤ H) (t : Ticket) (ht : C.Inside d limit t.job)
    (hk : t.pc ≤ k) :
    ∀ f ∈ descendPath C.fixed B d t, C.FrameSafe limit k f := by
  induction d generalizing t with
  | zero => simp [descendPath]
  | succ d ih =>
    intro f hf
    rw [descendPath] at hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact ⟨hd,ht,hk⟩
    have hc := Macro.Plan.select_guard (C.fixed_inside hd ht t.rev) B t.pc
    split at hf
    · contradiction
    rename_i z hz
    obtain ⟨hi,hu⟩ := hc z hz
    exact ih (Nat.le_of_succ_le hd) z hi (hu.trans hk) _ hf

def stack (S k : ℕ) : List Macro.Frame :=
  descendPath C.fixed (Walk.radix S (u H)) (treeDepth Q N) ⟨start S w m g,false,k⟩

def pop (S : ℕ) (l : List Macro.Frame) : Stream.Cursor.Dispatch (Gate (Registers u H S w m g)) :=
  unpack _ (unwind C.fixed (Walk.radix S (u H)) l)

theorem pop_stack (S k : ℕ) : C.pop u S (C.stack u S k) = C.issue u S k := by
  rw [pop,stack,path_eq]
  rfl

theorem stack_safe (hS : 0 < S) (hs : S ≤ 2*N) (hv : budget leaf H ≤ u H) (k : ℕ) :
    (C.stack u S k).length ≤ H ∧
    ∀ f ∈ C.stack u S k, C.FrameSafe (rangeLimit u H S w m g) k f := by
  have hd := (treeDepth_le C.order_pos C.room.log).trans C.room.Qle
  exact ⟨(path_length ..).trans hd,C.path_safe _ k hd _ (C.root_inside u hS hs hv) le_rfl⟩

end CoulombDynamics.Partition.Window.Driver
