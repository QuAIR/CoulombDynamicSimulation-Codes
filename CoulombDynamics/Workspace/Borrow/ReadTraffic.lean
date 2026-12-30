module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Loader
public import CoulombDynamics.Workspace.Borrow.LineDelivery

/-!
# Actual source requests during interval loading

Charge one possible source-index lookup to each bit of the literal
metadata row, even if that bit describes only an electron. The row
is visited in the paint pass. Earlier blocks revisited for alignment
supply predicates only. Every charged bit yields a physical gate,
so replay and uncomputation also fit the physical gate count.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Lookup

open Execution Model CoulombDynamics.Partition
open CoulombDynamics.Uniform (replicaOrder)
open CoulombDynamics.Frame (ScalarSample)
open ReadCursor ReadCursor.Overlay

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 800000

variable {n m g w Q b t l S : ℕ} {X I W : Type} [Fintype X] [DecidableEq X] [Fintype I] [Address I]

theorem controlled_length (s : Bit) (p : Code W) :
    p.length ≤ (Code.control s p).length := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [show Code.control s (a :: p) = controlGate s a ++ Code.control s p from rfl,
      List.length_append,List.length_cons]
    have h : 1 ≤ (controlGate s a).length := by cases a <;> simp [controlGate]
    omega

theorem active_length (s : Routing.Guard X t) (p : Code W) :
    p.length ≤ (s.control p).length := by
  rw [Routing.Guard.control,List.length_append,List.length_append,atBit,Code.length_onWires
    (controlWire _)]
  exact ((controlled_length _ _).trans (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _)

variable (d : ℕ → Bits I) (z : Block S X t ℕ)

theorem row_length (i : Fin S) : Fintype.card I ≤ (Block.insertAt d z i).length := by
  refine le_trans ?_ (active_length (z.test i) _)
  rw [Code.length_onWires,literal,Code.length_onWires,load_length]

theorem all_rows : S * Fintype.card I ≤ (Block.paint d z).length := by
  rw [Block.paint,length_sweep]
  exact le_trans (by simp) (Finset.sum_le_sum (fun i _ => row_length d z i))

variable [NeZero S]

theorem one_block (w : ℕ) (a : List (Block S X t ℕ)) :
    S * Fintype.card I ≤ (Block.insert d a z w).length := by
  simp only [Block.insert,List.length_append,Code.length_onWires,Block.compact]
  have := all_rows d z
  omega

theorem all_blocks (w : ℕ) (a u : List (Block S X t ℕ)) :
    u.length * (S * Fintype.card I) ≤ (Block.stream d w a u).length := by
  induction u generalizing a with
  | nil => simp [Block.stream]
  | cons z u ih =>
    rw [Block.stream,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (_ * _)]
    exact Nat.add_le_add (one_block d z _ _) (ih _)

variable {P : Parameters} {T : ℝ} (v : ScalarSample P T b)
  (s : Packed n v.Replica → Routing.Guard X t) (f : Guide S w → Routing.Guard X l)
  (ht : 1 ≤ t) (B : ℕ)

def fromSlots (Q : ℕ) (y : Overlay.Bank P.sources) (m g : ℕ) (R : Type) :
    Code (Loader.Wires n S w m g t l X R) :=
  Code.onWires (atInfo Function.Embedding.inl)
      (Block.stream (StaticSource.packed v n Q w y) w []
        ((catalog n (replicaOrder v)).scan s ht S B)) ++
    Code.onWires (atInfo (Function.Embedding.inl.trans Function.Embedding.inr)) (fill f) ++
    Code.onWires (atPatch (Function.Embedding.inr.trans Function.Embedding.inr))
      ((placement n S).circuit (rowTest w) (RecordWires m g))

theorem loader (hN : 2*v.records n ≤ 2^Q) (m g : ℕ) (R : Type) :
    let p := Loader.circuit (replicaOrder v) (Leaf.Source.src v w) s f ht B m g R
    p = fromSlots v s f ht B Q (slots v Q) m g R ∧
    B * (S * (13+17*w)) ≤ (Code.compile p).length := by
  dsimp only
  have he := funext (StaticSource.packed_eq v hN w)
  unfold Loader.circuit
  rw [he]
  refine ⟨rfl,?_⟩
  rw [Code.length_compile,List.length_append,List.length_append,Code.length_onWires]
  apply le_trans _ ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have h := all_blocks (StaticSource.packed v n Q w (slots v Q)) w []
    ((catalog n (replicaOrder v)).scan s ht S B)
  simpa only [Directory.scan,chunks_length,info_count] using h

end CoulombDynamics.Workspace.Borrow.Lookup
