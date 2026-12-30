module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Seeded
public import CoulombDynamics.Workspace.Routing.Partition

/-!
# Moving the selected pairs into a fixed prefix

Routing operates on the two full records as one payload, and leaves
every unpaired record untouched. The choice of witness permutation in
the correctness statement does not occur in the generated circuit.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix Function.Embedding
set_option synthInstance.maxSize 2048

abbrev FrontPool (m w a : ℕ) := Routing.Scratch m w ⊕ Fin (a+1)
abbrev FrontWires (n : ℕ) (D X : Type) (m w a : ℕ) :=
  Wires n D (X ⊕ FrontPool m w a)

variable {n k m w a : ℕ} {α β D X : Type} (p : Fin k × Bool ↪ Fin n)

def routeAt (D X : Type) (m w a : ℕ) :
    Routing.ArrayWires k (Bool × D) X m w ↪ FrontWires n D X m w a where
  toFun
    | .inl (i,b,j) => .inl (p (i,b), j)
    | .inr (.inl j) => .inr (.inl j)
    | .inr (.inr j) => .inr (.inr (.inl j))
  inj' := by
    rintro (⟨i,b,j⟩|j|j) (⟨i',b',j'⟩|j'|j') h <;> simp_all [p.injective.eq_iff]

theorem front_width (n : ℕ) (D X : Type) [Fintype D] [Address D] [Fintype X] (m w a : ℕ) :
    Fintype.card (FrontWires n D X m w a) ≤
      n*Fintype.card D + (Fintype.card X + (Routing.partitionMemory m w + (a+1))) := by
  rw [card_wires,Fintype.card_sum,Fintype.card_sum,Fintype.card_fin]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right
    (Routing.scratch_size m w) _) _) _

variable [Fintype D] [Address D] [DecidableEq D] [Fintype X] [DecidableEq X]
  (c : α ↪ Bits D) (r : β ↪ Bits X)

def frontCode (D : Type) [Fintype D] [Address D] (w a : ℕ) (s : Fin k → Routing.Guard X m) :
    Code (FrontWires n D X m w a) :=
  Code.onWires (routeAt p D X m w a) (Routing.partition w (Bool × D) s)

theorem front_length (D : Type) [Fintype D] [Address D] (w a : ℕ) (s : Fin k → Routing.Guard X m) :
    (frontCode p D w a s).length ≤ w*k*Routing.fuseCost m w (2*Fintype.card D) := by
  rw [frontCode,Code.length_onWires]
  simpa only [Fintype.card_prod,Fintype.card_bool] using
    Routing.partition_length w (Bool × D) s

def arrangement (D : Type) [Fintype D] [Address D] [DecidableEq D] (s : Fin k → Routing.Guard X m)
    (hk : k < 2^w) (z : β) : Equiv.Perm (Fin k) :=
  (Routing.partition_moves w (Bool × D) s hk (r z)).choose

theorem arrangement_stable (D : Type) [Fintype D] [Address D] [DecidableEq D]
    (s : Fin k → Routing.Guard X m) (hk : k < 2^w) (z : β) :
    Routing.Stable s (r z) (arrangement r D s hk z) :=
  (Routing.partition_moves w (Bool × D) s hk (r z)).choose_spec.1

abbrev start (c : α ↪ Bits D) (r : β ↪ Bits X) (n m w a : ℕ) :=
  seeded (FrontPool m w a) c r (fun _ => Equiv.refl (Fin n))

def routed (a : ℕ) (s : Fin k → Routing.Guard X m) (hk : k < 2^w) :=
  seeded (FrontPool m w a) c r (liftPairs p ∘ arrangement r D s hk)

theorem front_moves (a : ℕ) (s : Fin k → Routing.Guard X m) (hk : k < 2^w)
    (x : Fin n → α) (z : β) :
    Moves (frontCode p D w a s) (start c r n m w a (x,z)) (routed p c r a s hk (x,z)) := by
  apply Moves.onWires
  · let y : Fin k → Bits (Bool × D) := fun i bj => c (x (p (i,bj.1))) bj.2
    have hin : start c r n m w a (x,z) ∘ routeAt p D X m w a =
        Routing.arrayState m w (r z) y := by
      funext j
      rcases j with ⟨i,b,j⟩|j|j <;> rfl
    have hout : routed p c r a s hk (x,z) ∘ routeAt p D X m w a =
        Routing.arrayState m w (r z) (y ∘ arrangement r D s hk z) := by
      funext j
      rcases j with ⟨i,b,j⟩|j|j
      · change c (x (liftPairs p (arrangement r D s hk z) (p (i,b)))) j = _
        rw [liftPairs_at]
        rfl
      · rfl
      · rfl
    rw [hin,hout]
    exact (Routing.partition_moves w (Bool × D) s hk (r z)).choose_spec.2.1 y
  rw [rest_eq_iff]
  rintro (⟨i,j⟩|j) hj
  · have hi : i ∉ Set.range p := by
      rintro ⟨⟨l,b⟩,rfl⟩
      exact hj ⟨.inl (l,b,j),rfl⟩
    change c (x (liftPairs p (arrangement r D s hk z) i)) j = c (x i) j
    rw [liftPairs_off _ _ hi]
  rfl

theorem front_eval [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (a : ℕ) (s : Fin k → Routing.Guard X m) (hk : k < 2^w) :
    Program.eval (Code.compile (frontCode p D w a s)) * encode (start c r n m w a) =
      encode (routed p c r a s hk) := by
  apply on_basis
  rintro ⟨x,z⟩
  rw [← mulVec_mulVec,encode_ket,encode_ket]
  exact front_moves p c r a s hk x z

end CoulombDynamics.Workspace.Borrow
