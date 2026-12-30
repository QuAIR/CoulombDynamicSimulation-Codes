module

public import CoulombDynamics.Partition.MacroPath

/-!
# Finite words for the printer stack

Each entry is six fixed-length binary words and one bit. Truncating
to this representation changes no reachable instruction, even on
an empty or inverted call.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition

open Execution Macro CoulombDynamics.Uniform
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

namespace Macro

abbrev Field (b : ℕ) := Fin (2^b)
abbrev Packet (b : ℕ) :=
  Field b × Field b × Field b × Field b × Field b × Field b × Bool

def word (b x : ℕ) : Field b := ⟨x % 2^b,Nat.mod_lt _ (Nat.two_pow_pos b)⟩

def compress (b : ℕ) (f : Frame) : Packet b :=
  let j := f.request.job
  (word b f.level,word b j.warm,word b j.slots,word b j.data,
    word b j.scratch,word b f.request.pc,f.request.rev)

def decompress {b : ℕ} (p : Packet b) : Frame :=
  let (d,a,s,i,o,k,r) := p
  ⟨d.val,⟨⟨a.val,s.val,i.val,o.val⟩,r,k.val⟩⟩

theorem packet_card (b : ℕ) : Fintype.card (Packet b) = 2^(6*b+1) := by
  simp only [Packet,Field,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  rw [show 6*b+1 = b+(b+(b+(b+(b+(b+1))))) by omega]
  simp only [pow_add,pow_one]

theorem uncompress {b : ℕ} {f : Frame}
    (hd : f.level < 2^b) (ha : f.request.job.warm < 2^b)
    (hs : f.request.job.slots < 2^b) (hi : f.request.job.data < 2^b)
    (ho : f.request.job.scratch < 2^b) (hk : f.request.pc < 2^b) :
    decompress (compress b f) = f := by
  simp only [compress,decompress,word,Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt ho,Nat.mod_eq_of_lt hk]

end Macro

namespace Window.Driver

open Overhead

variable {N Q P S w H m g k : ℕ} {leaf : Overhead}
  (C : Driver leaf N Q P H m g w) (u : Overhead)

def pcBits (u : Overhead) : Overhead := (input+1+(u+4))*(u+1)

def wordBits (u : Overhead) : Overhead := input + 3 + portBits u + pcBits u

def stackBits (u : Overhead) : Overhead := input * (6*wordBits u+1)

include C in
theorem pc_bound (hs : S ≤ 2*N) :
    Walk.cursorBits S (u H) (u H) ≤ pcBits u H :=
  Nat.mul_le_mul_right _ (Walk.digitBits_linear (C.slots_le hs))

theorem frame_word {f : Macro.Frame}
    (hf : C.FrameSafe (rangeLimit u H S w m g) k f)
    (hs : S ≤ 2*N) (hk : k < 2^Walk.cursorBits S (u H) (u H)) :
    Macro.decompress (Macro.compress (wordBits u H) f) = f := by
  obtain ⟨hd,⟨h,hz⟩,hp⟩ := hf
  have hb : wordBits u H = H + 3 + portBits u H + pcBits u H := rfl
  have he := C.port_range u hs
  have ha : f.request.job.data ≤ f.request.job.scratch := by
    have := h.separated
    omega
  have ht := C.pc_bound u hs
  apply Macro.uncompress
  · exact lt_of_le_of_lt (by omega : f.level ≤ wordBits u H) Nat.lt_two_pow_self
  · exact lt_of_le_of_lt (h.warm.trans (by omega : 3 ≤ wordBits u H)) Nat.lt_two_pow_self
  · exact (C.slots_le h.capacity).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  · exact (ha.trans (by omega : f.request.job.scratch ≤ rangeLimit u H S w m g)).trans_lt
      (he.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  · exact lt_of_le_of_lt (by omega : f.request.job.scratch ≤ rangeLimit u H S w m g)
      (he.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  exact hp.trans_lt (hk.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

def compressedStack (S k : ℕ) : List (Macro.Packet (wordBits u H)) :=
  (C.stack u S k).map (Macro.compress _)

def readPacked (S k : ℕ) : Stream.Cursor.Dispatch (Gate (Registers u H S w m g)) :=
  C.pop u S ((C.compressedStack u S k).map Macro.decompress)

theorem readPacked_eq (hS : 0 < S) (hs : S ≤ 2*N) (hv : budget leaf H ≤ u H)
    (hk : k < 2^Walk.cursorBits S (u H) (u H)) :
    C.readPacked u S k = C.issue u S k ∧
    (C.compressedStack u S k).length * (6*wordBits u H+1) ≤ stackBits u H := by
  obtain ⟨hl,hf⟩ := C.stack_safe u hS hs hv k
  constructor
  · have he : (C.compressedStack u S k).map Macro.decompress = C.stack u S k := by
      rw [compressedStack,List.map_map]
      exact Eq.trans (List.map_congr_left (g:=id) (fun f h => C.frame_word u (hf f h) hs hk))
        (List.map_id _ )
    rw [readPacked,he,pop_stack]
  rw [compressedStack,List.length_map]
  exact Nat.mul_le_mul_right _ hl

end Window.Driver
end CoulombDynamics.Partition
