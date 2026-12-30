module

public import CoulombDynamics.Partition.ReadHeader
public import CoulombDynamics.Partition.Leaves
public import CoulombDynamics.Partition.RowOps

/-!
# Computing the address of each leaf record

One parallel layer supplies the absolute row numbers. Each row subtracts
its relative offset, scales the resulting head by the maximum leaf width
and adds its own offset back. The one-based result uses a double word.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open Execution Workspace Workspace.Network Workspace.Routing Natural ColorWord Parallel
open scoped Classical
set_option synthInstance.maxSize 2048

variable {n m g N Q w S : ℕ} {J V σ : Type}

namespace LeafKey

abbrev Source (w : ℕ) := Header w ⊕ Fin w

def rowNumber (w : ℕ) : WordNet (Source w) (2*w) :=
  resizeTo _ (Network.route Sum.inr)

def offset (w : ℕ) : WordNet (Source w) (2*w) :=
  resizeTo _ (Network.route (fun i => .inl (.inr (.inr (.inr (0,i))))))

def live (Q w : ℕ) : Network (Source w) Unit :=
  (Network.route Sum.inl).thenNet (Read.small w Q)

def address (Q w : ℕ) : WordNet (Source w) (2*w) :=
  Natural.sum
    (Natural.sum
      (product (minus (rowNumber w) (offset w)) (Natural.literal _ _ (leafWidth Q)))
      (offset w))
    (Natural.literal _ _ 1)

def pick (Q w : ℕ) : WordNet (Source w) (2*w) :=
  mux (live Q w) (address Q w) (Natural.literal _ _ 0)

def indices (S w : ℕ) : Bits (Block S (Fin w)) := fun z => digits w z.1.val z.2

def program (Q S w : ℕ) : Network (Block S (Header w)) (Block S (Fin (2*w))) :=
  applyRows (zip (keep S (Header w)) (constants _ (indices S w))) (pick Q w)

theorem on_row (x : Bits (Block S (Header w))) (i : Fin S) :
    get ((program Q S w).run x) i = (pick Q w).run (Sum.elim (get x i) (digits w i.val)) := by
  rw [program,get_applyRows,get_zip]
  rfl

theorem on_zero (Q : ℕ) (i : Fin S) :
    (pick Q w).run (Sum.elim 0 (digits w i.val)) = 0 := by
  rw [pick,run_mux]
  have he : (live Q w).run (Sum.elim 0 (digits w i.val)) () = 0 := Read.small_zero _ _
  rw [he,ite_eq_right (by decide : (0:Bit) ≠ 1)]
  exact digits_zero _

theorem zero (Q S w : ℕ) : (program Q S w).run 0 = 0 := by
  funext ⟨i,k⟩
  exact congrFun ((on_row (Q := Q) (w := w) 0 i).trans (on_zero Q i)) k

theorem bound (hs : S < 2^w) (hl : leafWidth Q < 2^w) :
    S * leafWidth Q < 2^(2*w) := by
  rw [two_mul,pow_add]
  exact (Nat.mul_le_mul_right _ hs.le).trans_lt (Nat.mul_lt_mul_of_pos_left hl (by positivity))

variable {x : Bits (Header w)} {L q : ℕ}

theorem address_eq (r : Read.Readout x q L) (hs : S < 2^w) (hl : leafWidth Q < 2^w)
    (hp : L < leafWidth Q) (i : Fin S) (hi : q ≤ i.val) :
    (address Q w).run (Sum.elim x (digits w i.val)) =
    digits (2*w) ((i.val - q) * leafWidth Q + q + 1) := by
  let y := Sum.elim x (digits w i.val)
  have hy : Reads y (rowNumber w) i.val :=
    (Reads.of_eq rfl (i.isLt.trans hs)).widen (by omega)
  let raw : WordNet (Source w) w :=
    Network.route (fun i => .inl (.inr (.inr (.inr (0,i)))))
  have hraw : Reads y raw q := r.offset
  have hq : Reads y (offset w) q := hraw.widen (by omega)
  have hL : leafWidth Q < 2^(2*w) := hl.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have he : (i.val - q) * leafWidth Q + q + 1 < 2^(2*w) :=
    (Nat.succ_le_of_lt (flat_lt (S := S) (L := leafWidth Q)
      (⟨i.val-q,by omega⟩,⟨q,r.proper.trans hp⟩))).trans_lt (bound hs hl)
  have hu := (hy.sub hq hi).mul (Reads.fixed _ hL) (by omega)
  have hv := hu.plus hq (by omega)
  have hs₀ : 1 < 2^(2*w) := by omega
  exact (hv.plus (Reads.fixed _ hs₀) he).eq

theorem pick_eq (r : Read.Readout x q L) (hs : S < 2^w) (hl : leafWidth Q < 2^w)
    (i : Fin S) (hi : q ≤ i.val) :
    (pick Q w).run (Sum.elim x (digits w i.val)) =
    digits (2*w) (if leafWidth Q ≤ L then 0 else (i.val-q)*leafWidth Q + q + 1) := by
  have he : (live Q w).run (Sum.elim x (digits w i.val)) () = 1 ↔ L < leafWidth Q :=
    r.small hl
  rw [pick,run_mux]
  by_cases h : L < leafWidth Q
  · rw [ite_eq_left (he.mpr h),ite_eq_right (not_le.mpr h)]
    exact address_eq r hs hl h i hi
  rw [ite_eq_right (mt he.mp h),ite_eq_left (le_of_not_gt h)]
  rfl

end LeafKey

namespace Layout

variable (A : Layout N S J V) (D : System n m g N w σ V)

theorem leaf_code (hS : S ≤ 2*N) (hw : 2*N < 2^w) (hl : leafWidth Q < 2^w) :
    (LeafKey.program Q S w).run (A.headers D) = Function.uncurry (digits (2*w) ∘ A.leafCode Q) := by
  funext ⟨i,k⟩
  change get _ i k = digits _ _ k
  rw [LeafKey.on_row]
  rcases A.cells.cases_row i with h|⟨j,q,rfl⟩
  · have he : get (A.headers D) i = 0 := funext fun a => A.cells.write_gap (A.metadata D) h a
    rw [he,LeafKey.on_zero,leafCode,A.cells.tabulate_gap _ _ h,digits_zero]
  have he : get (A.headers D) (A.cells.atRow j q) = A.metadata D j q :=
    funext fun a => A.cells.write_row (A.metadata D) j q a
  rw [he,LeafKey.pick_eq (A.readout D hw j q) (hS.trans_lt hw) hl _
    (show q.val ≤ A.cells.start j + q.val from Nat.le_add_left ..),leafCode,
    A.cells.tabulate_row,(A.span j).large_iff]
  simp only [Blocks.atRow,Nat.add_sub_cancel,len]
  by_cases h : leafWidth Q ≤ (A.span j).slots N <;> simp [h]

end Layout

end CoulombDynamics.Partition.Window
