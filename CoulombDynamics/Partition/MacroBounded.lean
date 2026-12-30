module

public import CoulombDynamics.Partition.MacroFinite

/-!
# Exact packed paths at a caller-supplied radix

The saved cursor at each level is a suffix of the argument. The
reader can choose its width from that argument alone, even when it
is called by a larger or reversed stream.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Partition.Window.Driver

open Execution Macro ColorWord CoulombDynamics.Uniform
open scoped Classical

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {N Q P S H m g w b k : ℕ} {leaf : Overhead}
  (C : Driver leaf N Q P H m g w) (u : Overhead)
  (hS : 0 < S) (hs : S ≤ 2*N) (hv : budget leaf H ≤ u H)

include hs in
theorem request_frame {f : Macro.Frame}
    (hf : C.FrameSafe (rangeLimit u H S w m g) k f) (hk : k < 2^b) :
    Macro.decompress (Macro.compress (wordBits u H+b) f) = f := by
  obtain ⟨hd,⟨h,hz⟩,hp⟩ := hf
  have hb : wordBits u H = H + 3 + portBits u H + pcBits u H := rfl
  have he := C.port_range u hs
  have ha : f.request.job.data ≤ f.request.job.scratch := by
    have := h.separated
    omega
  apply Macro.uncompress
  · exact lt_of_le_of_lt (by omega : f.level ≤ wordBits u H+b) Nat.lt_two_pow_self
  · exact lt_of_le_of_lt (h.warm.trans (by omega : 3 ≤ wordBits u H+b)) Nat.lt_two_pow_self
  · exact (C.slots_le h.capacity).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  · exact (ha.trans (by omega : f.request.job.scratch ≤ rangeLimit u H S w m g)).trans_lt
      (he.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  · exact (by omega : f.request.job.scratch ≤ rangeLimit u H S w m g).trans_lt
      (he.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  exact hp.trans_lt (hk.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

include hS hs hv in
theorem finite_decode (B : ℕ) (rev : Bool) (hk : k < 2^b) :
    (C.finitePath u S b B rev k).map Macro.decompress =
      descendPath C.fixed B (treeDepth Q N) ⟨start S w m g,rev,k⟩ := by
  have hd := (treeDepth_le C.order_pos C.room.log).trans C.room.Qle
  have hf := C.path_safe B k hd ⟨start S w m g,rev,k⟩ (C.root_inside u hS hs hv) le_rfl
  rw [C.finitePath_eq u hS hs hv,List.map_map]
  exact Eq.trans (List.map_congr_left (g:=id) (fun f h => C.request_frame u hs (hf f h) hk))
    (List.map_id _)

def argumentBits (k : ℕ) := Nat.clog 2 (k+1)

theorem argumentBits_le (hk : k < 2^b) : argumentBits k ≤ b :=
  Nat.clog_le_of_le_pow hk

def boundedPath (S B : ℕ) (rev : Bool) (k : ℕ) :=
  (C.finitePath u S (argumentBits k) B rev k).map Macro.decompress

include hS hs hv in
theorem boundedPath_eq (B : ℕ) (rev : Bool) (k : ℕ) :
    C.boundedPath u S B rev k =
      descendPath C.fixed B (treeDepth Q N) ⟨start S w m g,rev,k⟩ :=
  C.finite_decode u hS hs hv B rev (Nat.le_pow_clog (by decide) (k+1))

include hS hs hv in
theorem boundedPath_bits (B : ℕ) (rev : Bool) (hk : k < 2^b) :
    (C.finitePath u S (argumentBits k) B rev k).length * (6*(wordBits u H+argumentBits k)+1)
      ≤ H*(6*(wordBits u H+b)+1) := by
  rw [C.finitePath_eq u hS hs hv,List.length_map]
  have hd := (treeDepth_le C.order_pos C.room.log).trans C.room.Qle
  have hb := argumentBits_le hk
  exact Nat.mul_le_mul ((path_length ..).trans hd) (by omega)

end CoulombDynamics.Partition.Window.Driver