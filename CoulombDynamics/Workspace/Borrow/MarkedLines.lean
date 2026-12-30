module

public import CoulombDynamics.Workspace.Borrow.IssuedLines
public import CoulombDynamics.Uniform.Stream.TaggedBuilt

/-!
# The labelled generator for arbitrary pairings

The compiled line-address rotation runs only on data wires. Neither
the control state nor the pulse data depends on the assignment of
physical record numbers. The same read path works for a supplied
full order and for the in-place extension of an endpoint prefix.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Listing

open Execution Model CoulombDynamics.FinalTime
open CoulombDynamics.Uniform.Walk

variable {n k m g w d l r b : ℕ} {p : Parameters} {T ε G : ℝ} {e : Pairing n k}
  (x : LineOrder e) (hn : n ≤ 2^b)

namespace LineOrder

variable {D A : Type}

theorem translate_eq (v : Wires n D A) : translateWire (pairing_bound e) hn x.labels v =
    number D A (rename k x.labels) v := by
  rw [wire_number]
  rcases v with ⟨i,z⟩|z
  · exact (Turn.read_wire (pairing_bound e) hn x.labels i z).symm
  rfl

def address : Wires n D A ↪ Wires n D A where
  toFun := translateWire (pairing_bound e) hn x.labels
  inj' := by
    intro i j h
    exact (number D A (rename k x.labels)).injective
      ((x.translate_eq hn i).symm.trans (h.trans (x.translate_eq hn j)))

theorem address_eq : x.address (D:=D) (A:=A) hn =
    (number D A (rename k x.labels)).toEmbedding :=
  Function.Embedding.ext (x.translate_eq hn)

end LineOrder

variable (y : MarkedBuilt (Paired (donors n k (pairing_bound e))) (lab p T : Op n m g) ε w G d l r)

def marked_for : MarkedBuilt (Paired e) (lab p T : Op n m g) ε w G d l r :=
  ⟨built_for x y.base,(y.marked.onWires (x.address hn)).cast (by rw [x.address_eq hn]; rfl)⟩

theorem marked_ask (B : ℕ) (rev : Bool) (j : ℕ) :
    (marked_for x hn y).port.ask B rev j =
      (y.port.ask B rev j).map (Tagged.map (x.address hn)) := rfl

theorem marked_emit :
    (marked_for x hn y).labelled.tags.map Tagged.gate = mapProgram k x.labels y.base.p :=
  (marked_for x hn y).labelled.decode

namespace InPlace

def marked_pairs (e : Pairing n k) (hn : n ≤ 2^b)
    (y : MarkedBuilt (Paired (donors n k (pairing_bound e))) (lab p T : Op n m g) ε w G d l r) :
    MarkedBuilt (Paired e) (lab p T : Op n m g) ε w G d l r :=
  marked_for (supplied e) hn y

theorem marked_setup (a : Table n) (ha : a = completeTable k (raw e)) :
    (restored k a).line = raw e ∧ probes k (raw e) ≤ 9*n ∧
      (y.base.p.map portTime).sum ≤ y.base.p.length*perGate ∧ memory b ≤ words*(b+1) ∧
      ∀ B rev j, (marked_pairs e hn y).port.ask B rev j =
        (y.port.ask B rev j).map (Tagged.map ((fromTable e a ha).address hn)) := by
  subst a
  exact ⟨restored_eq e,probes_le e,time_total _,memory_le _,fun _ _ _ => rfl⟩

end InPlace
end CoulombDynamics.Workspace.Borrow.Listing
