module

public import CoulombDynamics.Workspace.Borrow.BuiltAccess
public import CoulombDynamics.Uniform.Stream.Issued

/-!
# One pointwise port for each prescribed line order

The outer decoder first requests the canonical gate, then transforms
its zero, one or two data ports by the compiled rotation and one read
per port. An idle event requires no access to the line order.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Listing

open Execution Model CoulombDynamics.FinalTime
open CoulombDynamics.Uniform.Walk

variable {n k m g w d l r b : ℕ} {p : Parameters} {T ε G : ℝ} {e : Pairing n k}
  (x : LineOrder e) (hn : n ≤ 2^b)
  (y : Issued (Paired (donors n k (pairing_bound e))) (lab p T : Op n m g) ε w G d l r)

def issue_for : Issued (Paired e) (lab p T : Op n m g) ε w G d l r :=
  ⟨built_for x y.base,(y.port.map (x.changeGate hn)).cast (by
    rw [show x.changeGate (D:=RecordWires m g) (A:=Fin w) hn = mapGate k x.labels from
      funext (x.change_eq hn)]
    rfl)⟩

theorem ask_for (B : ℕ) (rev : Bool) (j : ℕ) :
    (issue_for x hn y).port.ask B rev j =
      (y.port.ask B rev j).map (x.changeGate hn) := rfl

theorem feed_for {β : Type}
    (consumer : β → Gate (Wires n (RecordWires m g) (Fin w)) → β) (u : β) :
    (issue_for x hn y).port.run (radix l r) consumer (fuel l r) u =
      ((mapProgram k x.labels y.base.p).foldl consumer u,0) :=
  (Uniform.Stream.Port.controller _ (issue_for x hn y).port consumer u).1

namespace InPlace

def issue_pairs (e : Pairing n k) (hn : n ≤ 2^b)
    (y : Issued (Paired (donors n k (pairing_bound e))) (lab p T : Op n m g) ε w G d l r) :
    Issued (Paired e) (lab p T : Op n m g) ε w G d l r :=
  issue_for (supplied e) hn y

theorem after_setup (a : Table n) (ha : a = completeTable k (raw e))
    (B : ℕ) (rev : Bool) (j : ℕ) :
    (issue_pairs e hn y).port.ask B rev j =
      (y.port.ask B rev j).map ((fromTable e a ha).changeGate hn) := by
  subst a
  rfl

end InPlace
end CoulombDynamics.Workspace.Borrow.Listing
