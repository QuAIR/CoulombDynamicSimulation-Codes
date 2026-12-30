module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.DispatchSetup
public import CoulombDynamics.Partition.LeafRates

/-!
# Constant bits for a padded transfer

No search for the inverse of the packing map is needed. Each destination
row contributes its own odd key, computed from the physical row number.
Source rows, unused rows, all payloads and both sort workspaces are zero.
-/

@[expose] public section

namespace CoulombDynamics.Partition.Transit

open Execution Workspace Workspace.Routing Window ColorWord

variable {s t : ℕ} {I T : Type}

def rowTag (s t r : ℕ) : ℕ :=
  if s ≤ r ∧ r < s+t then 2*(r-s+1)+1 else 0

theorem rowTag_bound (s t r : ℕ) : rowTag s t r ≤ 2*t+1 := by
  unfold rowTag
  split <;> omega

def rowBit (s t r j : ℕ) : Bit :=
  ⟨rowTag s t r / 2^j % 2,Nat.mod_lt _ (by decide)⟩

def packedBits (s t w : ℕ) (I : Type) : Bits (Exchange.Wires (rankBits s t) w I)
  | .inl (i,.inl j) => rowBit s t i.val j.val
  | .inl (_,.inr _) => 0
  | .inr _ => 0

noncomputable section

variable {f : T → ℕ} {hf : Function.Injective f} {ht : ∀ j, f j < t}
  (cover : ∀ r, r < t → ∃ j, f j = r)

include cover in
theorem tag_eq (i : Index (rankBits s t + 1)) :
    tags (packRows s t f hf ht) f 0 i = rowTag s t i.val := by
  rcases cases_cell (packRows s t f hf ht) i with hi|⟨u,rfl⟩|⟨j,rfl⟩
  · rw [tags,expand_off _ _ _ hi,rowTag]
    refine (ite_eq_right ?_).symm
    intro h
    obtain ⟨j,hj⟩ := cover (i.val-s) (by omega)
    apply hi
    exact ⟨.inr j,Fin.ext (show s+f j = i.val by omega)⟩
  · rw [source_tag]
    change 2*0 = rowTag s t u.val
    rw [rowTag,ite_eq_right (by omega)]
  rw [target_tag]
  change 2*(f j+1)+1 = rowTag s t (s+f j)
  have := ht j
  rw [rowTag,ite_eq_left (by omega)]
  omega

include cover in
theorem packed_literal (s w : ℕ) (I : Type) :
    literal (packRows s t f hf ht) f w I = packedBits s t w I := by
  funext a
  rcases a with ⟨i,j|j⟩|j
  · change digits (w+1) (tags (packRows s t f hf ht) f 0 i) j = rowBit s t i.val j.val
    rw [tag_eq cover]
    exact Fin.ext (digit _ _)
  · change expand (packRows s t f hf ht) (0 : Fin s → Bits I) 0 i j = 0
    rcases cases_cell (packRows s t f hf ht) i with hi|⟨u,rfl⟩|⟨u,rfl⟩
    · rw [expand_off _ _ _ hi]; rfl
    · rw [expand_on]; rfl
    rw [expand_on]; rfl
  rfl

theorem flat_cover (s L r : ℕ) (hr : r < s*L) :
    ∃ j : Slots s L, flat j = r := by
  have hL : 0 < L := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt hr)
  refine ⟨(⟨r/L,(Nat.div_lt_iff_lt_mul hL).mpr hr⟩,⟨r%L,Nat.mod_lt _ hL⟩),?_⟩
  change r/L*L + r%L = r
  rw [Nat.mul_comm,Nat.div_add_mod]

theorem dispatch_literal (s t w : ℕ) (I : Type) :
    literal (Dispatch.pads s t) Fin.val w I = packedBits s t w I :=
  packed_literal (fun r h => ⟨⟨r,h⟩,rfl⟩) s w I

theorem leaf_literal (s Q w : ℕ) (I : Type) :
    literal (LeafTransfer.plan s Q) flat w I = packedBits s (s * leafWidth Q) w I :=
  packed_literal (flat_cover _ _) s w I

/-- A drop-in alternative to `device` with no range tests on embeddings. -/
def packedDevice [Fintype T] [Address T] (s t : ℕ)
    (e : (Fin s ⊕ T) ↪ Index (rankBits s t+1)) (w : ℕ) (I : Type) [Fintype I] [Address I] :
    Code (Wires (Fin s) T I (rankBits s t) w) :=
  let p := Dock.openBank (slot e) (packedBits s t w I)
  p ++ Code.onWires Function.Embedding.inr (Exchange.apply _ w I) ++ Code.inverse p

include cover in
theorem device_eq [Fintype T] [Address T] (s w : ℕ) (I : Type) [Fintype I] [Address I] :
    device (packRows s t f hf ht) f w I =
      packedDevice s t (packRows s t f hf ht) w I := by
  rw [device,stage,packed_literal cover]
  rfl

theorem dispatch_device (s t w : ℕ) (I : Type) [Fintype I] [Address I] :
    device (Dispatch.pads s t) Fin.val w I = packedDevice s t (Dispatch.pads s t) w I :=
  device_eq (fun r h => ⟨⟨r,h⟩,rfl⟩) s w I

theorem leaf_device (s Q w : ℕ) (I : Type) [Fintype I] [Address I] :
    device (LeafTransfer.plan s Q) flat w I =
      packedDevice s (s * leafWidth Q) (LeafTransfer.plan s Q) w I :=
  device_eq (flat_cover _ _) s w I

end

end CoulombDynamics.Partition.Transit
