module

public import CoulombDynamics.Partition.MarkedCharge

/-!
# Tagged access from an enclosing controller

An enclosing walk may have a different radix and may request reversed
order. The numerical path is still of bounded length. Its stored cursor
is a suffix of the caller's word, so its space is charged at the
caller's bit width. No estimate here requires the root walk's radix.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Window.Driver

open Execution Macro ColorWord CoulombDynamics.Uniform Stream.Cursor
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {N Q P H m g w S z k b : ℕ} {leaf : Overhead}
  (C : Driver leaf N Q P H m g w) (u : Overhead)
  (hS : 0 < S) (hs : S ≤ 2*N) (hv : budget leaf H ≤ u H)

def requestPath (S B : ℕ) (rev : Bool) (k : ℕ) :=
  descendPath C.fixed B (treeDepth Q N) ⟨start S w m g,rev,k⟩

include hS hs hv in
theorem request_safe (B : ℕ) (rev : Bool) (k : ℕ) :
    (C.requestPath S B rev k).length ≤ H ∧
    ∀ f ∈ C.requestPath S B rev k, C.FrameSafe (rangeLimit u H S w m g) k f := by
  have hd := (treeDepth_le C.order_pos C.room.log).trans C.room.Qle
  exact ⟨(path_length ..).trans hd,C.path_safe _ k hd _ (C.root_inside u hS hs hv) le_rfl⟩

def requestWords (S b B : ℕ) (rev : Bool) (k : ℕ) :
    List (Macro.Packet (wordBits u H+b)) :=
  C.finitePath u S b B rev k

include hS hs hv in
theorem requestWords_eq (b B : ℕ) (rev : Bool) (k : ℕ) :
    C.requestWords u S b B rev k = (C.requestPath S B rev k).map (Macro.compress (wordBits u H+b)) :=
  C.finitePath_eq u hS hs hv b B rev k

include hS hs hv in
theorem request_decode (B : ℕ) (rev : Bool) (hk : k < 2^b) :
    (C.requestWords u S b B rev k).map Macro.decompress = C.requestPath S B rev k :=
  C.finite_decode u hS hs hv B rev hk

namespace LocalLabels

variable {C} (a : C.LocalLabels z)

def relay (hS : 0 < S) (b B : ℕ) (rev : Bool) (k : ℕ) :
    Dispatch (Tagged (Registers u H S w m g) z) :=
  a.labelledReturn u hS B ((C.requestWords u S b B rev k).map Macro.decompress)

theorem relay_eq (B : ℕ) (rev : Bool) (hk : k < 2^b) :
    a.relay u hS b B rev k = (a.paired u hS hs hv).port.ask B rev k := by
  rw [relay,C.request_decode u hS hs hv B rev hk,a.ask_stack]
  rfl

include hs hv in
theorem relay_fits (B : ℕ) (rev : Bool) (hk : k < 2^b) :
    Within (u H) (u H) (a.relay u hS b B rev k) := by
  rw [a.relay_eq u hS hs hv B rev hk,Stream.Port.correct]
  apply within_dispatch
  have hf := (a.sourceWalk u hS hs hv).bound.fits
  split
  · exact hf.reverse
  exact hf

def charge (hS : 0 < S) (b B : ℕ) (rev : Bool) (k : ℕ) : ℕ :=
  let l := C.requestWords u S b B rev k
  2*((l.map Macro.decompress).map C.frameCharge).sum +
    l.length*(6*(wordBits u H+b)+1) + (l.length+1)*labelBits z +
    (a.relay u hS b B rev k).access

def relayPrice (leaf u : Overhead) (H b z : ℕ) : ℕ :=
  2*(H*frameRate leaf H) + H*(6*(wordBits u H+b)+1) +
    (H+1)*labelBits z + (2*u H+1+u H)

include hs hv in
theorem charge_le (B : ℕ) (rev : Bool) (hk : k < 2^b) :
    a.charge u hS b B rev k ≤ relayPrice leaf u H b z := by
  obtain ⟨hl,hf⟩ := C.request_safe u hS hs hv B rev k
  have ht := (sum_le (fun x hx => C.frame_le (hf x hx))).trans (Nat.mul_le_mul_right _ hl)
  have he : (C.requestWords u S b B rev k).length ≤ H := by
    rw [C.requestWords_eq u hS hs hv,List.length_map]
    exact hl
  simp only [charge,C.request_decode u hS hs hv B rev hk]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ ht)
    (Nat.mul_le_mul_right _ he)) (Nat.mul_le_mul_right _ (Nat.succ_le_succ he)))
      (a.relay_fits u hS hs hv B rev hk).access

end LocalLabels
end CoulombDynamics.Partition.Window.Driver
