module

public import CoulombDynamics.Partition.LeafKeyCost
public import CoulombDynamics.Partition.Staging

/-!
# Gate lists that extract all small groups

The address words stay outside the bank of leaf solvers. In particular
every ideal leaf output has the same address words as the input, so the
inverse transfer restores the original physical layout.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.LeafTransfer

open Execution ColorWord Workspace Workspace.Routing Workspace.Borrow
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

variable {n m g N S Q w k : ℕ} {J V σ M : Type}

abbrev Windows (S Q w m g : ℕ) := Slots S (leafWidth Q) × Row w m g
abbrev Keys (S w : ℕ) := Block S (Fin (2*w))
abbrev Scratch (k S Q w m g : ℕ) (M : Type) :=
  Keys S w ⊕ Windows S Q w m g ⊕ (Fin S × M) ⊕
    Parallel.Work (LeafKey.program Q S w) ⊕ Exchange.Wires k (2*w) (Row w m g)
abbrev Wires (k S Q w m g : ℕ) (M : Type) :=
  Array S w m g ⊕ Scratch k S Q w m g M

abbrev Plan (k S Q : ℕ) := (Fin S ⊕ Slots S (leafWidth Q)) ↪ Index (k+1)

def probe : (Block S (Header w) ⊕ Keys S w ⊕ Parallel.Work (LeafKey.program Q S w)) ↪
    Wires k S Q w m g M where
  toFun
    | .inl (i,a) => .inl (i,.inl a)
    | .inr (.inl k) => .inr (.inl k)
    | .inr (.inr s) => .inr (.inr (.inr (.inr (.inl s))))
  inj' := by rintro (⟨i,a⟩|a|a) (⟨j,b⟩|b|b) h <;> simp_all

def channel : Transit.Wires (Fin S) (Slots S (leafWidth Q)) (Row w m g) k (2*w) ↪
    Wires k S Q w m g M where
  toFun
    | .inl (.inl a) => .inr (.inl a)
    | .inl (.inr (.inl s)) => .inl s
    | .inl (.inr (.inr t)) => .inr (.inr (.inl t))
    | .inr r => .inr (.inr (.inr (.inr (.inr r))))
  inj' := by rintro ((a|a|a)|a) ((b|b|b)|b) h <;> simp_all

def localBank (i : Fin S) : (LeafBus Q w m g ⊕ M) ↪ Wires k S Q w m g M where
  toFun
    | .inl (j,a) => .inr (.inr (.inl ((i,j),a)))
    | .inr t => .inr (.inr (.inr (.inl (i,t))))
  inj' := by rintro (⟨j,a⟩|a) (⟨q,b⟩|b) h <;> simp_all

theorem apart (i j : Fin S) (h : i ≠ j) :
    Apart (localBank (Q := Q) (w := w) (m := m) (g := g) (k := k) (M := M) i)
      (localBank j) := by
  rintro (⟨q,a⟩|a) (⟨r,b⟩|b) <;> simp [localBank,h]

def transfer (e : Plan k S Q) (w m g : ℕ) (M : Type) : Code (Wires k S Q w m g M) :=
  Code.onWires probe (Parallel.clean (LeafKey.program Q S w)) ++
    Code.onWires channel (Transit.device e flat (2*w) (Row w m g))

def state (k Q : ℕ) (M : Type) (a : Bits (Array S w m g)) (x : Fin S → ℕ)
    (v : Slots S (leafWidth Q) → Bits (Row w m g)) : Bits (Wires k S Q w m g M) :=
  Sum.elim a (Sum.elim (Function.uncurry (digits (2*w) ∘ x))
    (Sum.elim (Function.uncurry v) 0))

variable [Fintype M] (e : Plan k S Q)

theorem probe_moves (a : Bits (Array S w m g)) (x : Fin S → ℕ)
    (h : (LeafKey.program Q S w).run (fun i => a (i.1,.inl i.2)) =
      Function.uncurry (digits (2*w) ∘ x)) :
    Moves (Code.onWires probe (Parallel.clean (LeafKey.program Q S w)))
      (Sum.elim a 0) (state k Q M a x 0) := by
  apply Moves.onWires
  · have ht := Parallel.clean_zero (LeafKey.program Q S w) (fun i => a (i.1,.inl i.2))
    rw [h] at ht
    convert ht using 1 <;> funext i <;> rcases i with i|i|i <;> rfl
  rw [rest_eq_iff]
  rintro (a|b|c) h
  · rfl
  · exact False.elim (h ⟨.inr (.inl b),rfl⟩)
  · rcases c with c|c <;> rfl

theorem channel_moves (hl : S * leafWidth Q < 2^(2*w))
    (x : Fin S → ℕ) (a u : Fin S → Bits (Row w m g))
    (v : Slots S (leafWidth Q) → Bits (Row w m g))
    (h : Transit.Match flat x a u 0 v) :
    Moves (Code.onWires channel (Transit.device e flat (2*w) (Row w m g)))
      (state k Q M (Function.uncurry a) x 0) (state k Q M (Function.uncurry u) x v) := by
  apply Moves.onWires
  · have ht := Transit.moves e flat x a 0 flat_injective
      (fun t => (Nat.succ_le_of_lt (flat_lt t)).trans_lt hl) h
    convert ht using 1 <;> funext i <;> rcases i with (i|i|i)|i <;> rfl
  rw [rest_eq_iff]
  rintro (i|i|i|i) h
  · exact False.elim (h ⟨.inl (.inr (.inl i)),rfl⟩)
  · rfl
  · exact False.elim (h ⟨.inl (.inr (.inr i)),rfl⟩)
  · rfl

def staged (A : Layout N S J V) (D : System n m g N w σ V) (k Q : ℕ) (M : Type)
    (x : A.States D) :=
  state k Q M (Function.uncurry (A.retained D Q x)) (A.leafCode Q) (A.outgoing D Q x)

theorem sends (A : Layout N S J V) (D : System n m g N w σ V)
    (hS : S ≤ 2*N) (hw : 2*N < 2^w) (hl : leafWidth Q < 2^w) (x : A.States D) :
    Moves (transfer e w m g M) (Sum.elim (A.write D x) 0) (staged A D k Q M x) := by
  have he : (fun i : Block S (Header w) => A.write D x (i.1,.inl i.2)) = A.headers D :=
    funext fun _ => A.extract_header D x _ _
  have ht := probe_moves (M := M) (k := k) (Q := Q) (A.write D x) (A.leafCode Q)
    (by rw [he]; exact A.leaf_code D hS hw hl)
  exact ht.append (channel_moves e (LeafKey.bound (hS.trans_lt hw) hl) _ _ _ _ (A.leaf_match D Q x))

end CoulombDynamics.Partition.Window.LeafTransfer
