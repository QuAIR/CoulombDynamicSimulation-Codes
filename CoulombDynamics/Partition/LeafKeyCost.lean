module

public import CoulombDynamics.Partition.LeafKeys

/-!
# Depth and space of the leaf-routing addresses
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.LeafKey

open Execution Workspace Workspace.Network Workspace.Routing Natural ColorWord Parallel
set_option synthInstance.maxSize 2048

def cost (w : ℕ) := 300*w + (2*w)^2 + 10*fee (2*w) + 100

theorem live_size (Q w : ℕ) : (live Q w).size ≤ 12*w + 15 + fee w := by
  rw [live,size_thenNet,size_route,Read.small,size_times,Read.valid_size,header_count]
  have h := size_less (Read.slots w) (Natural.literal _ w (leafWidth Q))
  rw [Read.slots,Read.word_size,size_literal] at h
  unfold Read.slots
  omega

theorem address_size (Q w : ℕ) : (address Q w).size ≤ 16*w + 4*fee (2*w) := by
  let l := Natural.literal (Source w) (2*w) (leafWidth Q)
  let b := minus (rowNumber w) (offset w)
  let c := product b l
  have he : b.size ≤ 8*w + fee (2*w) := by
    refine (size_minus _ _).trans ?_
    simp only [rowNumber,offset,size_resizeTo,size_route,Fintype.card_fin]
    omega
  have hf : c.size ≤ 10*w + 2*fee (2*w) := by
    refine (size_product _ _).trans ?_
    rw [show l.size = 2*w from size_literal ..]
    omega
  have hg : (Natural.sum c (offset w)).size ≤ 14*w + 3*fee (2*w) := by
    refine (Natural.size_sum ..).trans ?_
    simp only [offset,size_resizeTo,size_route,Fintype.card_fin]
    omega
  refine (Natural.size_sum (Natural.sum c (offset w)) (Natural.literal _ _ 1)).trans ?_
  rw [size_literal]
  omega

theorem pick_size (Q w : ℕ) :
    (pick Q w).size ≤ 90*w + (2*w)^2 + 5*fee (2*w) + 16 := by
  refine (size_mux ..).trans ?_
  rw [size_literal,Fintype.card_fin]
  have := fee_mono (show w ≤ 2*w by omega)
  have := live_size Q w
  have := address_size Q w
  omega

theorem program_rate (Q S w : ℕ) : Rate (program Q S w) S (cost w) := by
  have hc := constants_rate (Block S (Header w)) (indices S w) (n := S) (a := w+1)
    (by simp [Block,Fintype.card_prod,Nat.mul_add]) (by omega)
  refine (applyRows_rate (zip_rate (keep_rate _ _) hc) _).lift ?_
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,Fintype.card_fin,cost]
  have := pick_size Q w
  omega

end CoulombDynamics.Partition.Window.LeafKey
