module

public import CoulombDynamics.Workspace.Borrow.Area
public import CoulombDynamics.Workspace.Borrow.Commands

/-!
# Complete reversible loader for a packed interval

An interval is populated in three passes. The first streams the static
metadata, the second writes the dynamic descriptors and the last exchanges
the electronic payloads with a prefix of the input array.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Loader

open Execution Function.Embedding CoulombDynamics.Partition
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1400000

abbrev Pool (t l w : ℕ) := Block.StreamPool t w ⊕ Routing.Pool l ⊕ Routing.Pool (rowCost w)
abbrev Store (S w m g t l : ℕ) (R : Type) := Extra (Window.Array S w m g) R (Pool t l w)
abbrev Wires (n S w m g t l : ℕ) (X R : Type) :=
  WindowArea (FrontRows n S) X R (Pool t l w) S w m g

def scratch (t l w : ℕ) := Block.streamMemory t w + ((l+2)+(rowCost w+2))

theorem pool_bound (t l w : ℕ) : Fintype.card (Pool t l w) ≤ scratch t l w := by
  rw [Fintype.card_sum,scratch]
  apply Nat.add_le_add (Block.stream_space _ _)
  simp [Routing.Pool]
  omega

theorem store_count (S w m g t l : ℕ) (R : Type) [Fintype R] :
    Fintype.card (Store S w m g t l R) ≤
      (S * (13+17*w+2*(3*Nat.clog 2 (2*m+1)+Nat.clog 2 g)) + Fintype.card R) + scratch t l w := by
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Window.row_count]
  exact Nat.add_le_add_left (pool_bound _ _ _) _

variable {n S w m g t l : ℕ} {σ X : Type} [Fintype σ] [Fintype X] [DecidableEq X]
    [NeZero S] (order : σ ≃ Fin (Fintype.card σ)) (src : σ → Bits (Window.Position w))
    (s : Packed n σ → Routing.Guard X t) (f : Guide S w → Routing.Guard X l)
    (ht : 1 ≤ t) (B : ℕ)

def circuit (m g : ℕ) (R : Type) : Code (Wires n S w m g t l X R) :=
  Code.onWires (atInfo inl) (Block.stream (original (consecutive n σ) src (catalog n order)) w []
      ((catalog n order).scan s ht S B)) ++
    Code.onWires (atInfo (inl.trans inr)) (fill f) ++
    Code.onWires (atPatch (inr.trans inr))
      ((placement n S).circuit (rowTest w) (RecordWires m g))

def cost (S B t l w a : ℕ) :=
  B*Block.blockCost S t w (13+17*w) B + S*(13+17*w)*(4*l+2+5) +
    3*S*(4*rowCost w+2+5*(3*a))

theorem length (m g : ℕ) (R : Type) :
    (circuit order src s f ht B m g R).length ≤
      cost S B t l w (Fintype.card (RecordWires m g)) := by
  simp only [circuit,List.length_append,Code.length_onWires,cost]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · have hh := Block.stream_length (original (consecutive n σ) src (catalog n order)) w []
      ((catalog n order).scan s ht S B) (r:=B) (by simp [Directory.scan])
    simpa only [Directory.scan,chunks_length,info_count] using hh
  · simpa only [Fintype.card_prod,Fintype.card_fin,info_count] using fill_length f
  exact ((placement n S).circuit_length (rowTest w) _).trans
    (Nat.mul_le_mul_right _ (candidates_bound n S))

variable {B} (R : Type) [Fintype R] [DecidableEq R] (z : Bits X)
    {slots den : ℕ} (hs : ((catalog n order).addresses s z).length ≤ slots) (hS : slots ≤ S)
    (hB : Fintype.card (Packed n σ) ≤ B*S) (hw : Fintype.card (Packed n σ) < 2^w)
    (hu : S ≤ n/2)
    (hf : ∀ i, (f i).bit z = descriptors w i.1.val slots ((catalog n order).addresses s z).length den i.2)
    {π : Equiv.Perm (Fin (n/2))} (ha : Aligned ((catalog n order).entry s z) π)

include hs hS hB hw hu hf ha in
theorem moves (x : FrontRows n S → Model.Record m g) :
    let e := (catalog n order).entry s z
    let pick := ha.take (hs.trans hS) hu
    Moves (circuit order src s f ht B m g R)
      (waiting (recordCode m g ∘ x) z 0)
      (waiting (pruned pick (recordCode m g ∘ x)) z
        (Window.store (consecutive n σ).label (consecutive n σ).decode e
          (fun v => ((catalog n order).key v).val) src S 1 slots den (x ∘ pick))) := by
  let a := catalog n order
  let p := consecutive n σ
  let d := original p src a
  let e := a.entry s z
  let pick := ha.take (hs.trans hS) hu
  let y := recordCode m g ∘ x
  let v := guidance p src e (fun v => (a.key v).val) slots den (S:=S)
  let u := Window.store p.label p.decode e (fun v => (a.key v).val) src S 1 slots den (x ∘ pick)
  have hw' : S < 2^w := (hu.trans (Indexed.boundary n σ)).trans_lt hw
  have h₁ := Block.load_stream d hw' z (a.scan s ht S B)
    (by rw [a.scan_collect s ht z hB]; exact hs.trans hS)
  rw [a.scan_collect s ht z hB] at h₁
  have h₂ := fill_moves f z (Function.uncurry (tableRows S d (a.addresses s z)))
  simp only [hf] at h₂
  rw [add_descriptors _ _ _ _ _ _ _] at h₂
  have hx := atInfo_moves R (inl (β:=Routing.Pool l ⊕ Routing.Pool (rowCost w))) y z h₁
  rw [empty_zero] at hx
  refine (hx.append (atInfo_moves R (inl.trans inr) y z h₂)).append ?_
  refine atPatch_moves R _ z u (store_guidance p src e _ hs den (x ∘ pick)) ?_
  have hidx : Indexed order e v := indexed_guidance src order e slots den
  refine (hidx.graph hw ha (hs.trans hS) hu).moves y (Packing.fields u) ?_ ?_
  · exact p.fields_at e _ src _ hs hS den (x ∘ pick)
  exact p.fields_off e _ src _ hs hS den (x ∘ pick)

end CoulombDynamics.Workspace.Borrow.Loader
