module

public import CoulombDynamics.Workspace.Borrow.BuiltListing
public import CoulombDynamics.Workspace.Borrow.LineDelivery
public import CoulombDynamics.Uniform.Stream.Mapped

/-!
# Emitting the typed program at externally supplied addresses

The arbitrary line order can be read from an immutable complete list.
An alternative constructs exactly that list in the supplied n cells
and restores them after emission. The only table reads during a gate
are its two possible terminal record ports.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Listing

open Execution Model CoulombDynamics.FinalTime
open CoulombDynamics.Uniform.Stream.Cursor CoulombDynamics.Uniform.Walk

variable {n k m g w d l r b : ℕ} {p : Parameters} {T ε G : ℝ} {e : Pairing n k}
  (x : LineOrder e)
  (y : Execution.Built (Paired (donors n k (pairing_bound e))) (lab p T : Op n m g) ε w G d l r)

theorem built_access (hn : n ≤ 2^b) (B j : ℕ) :
    Uniform.Stream.Cursor.dispatch B (built_for x y).walk.code j =
      (Uniform.Stream.Cursor.dispatch B y.walk.code j).map (x.changeGate hn) := by
  have he : x.changeGate (D:=RecordWires m g) (A:=Fin w) hn = mapGate k x.labels :=
    funext (x.change_eq hn)
  rw [he]
  exact dispatch_map B (mapGate k x.labels) y.walk.code j

theorem built_feed (hn : n ≤ 2^b) {β : Type}
    (consumer : β → Gate (Wires n (RecordWires m g) (Fin w)) → β) (u : β) :
    y.walk.feed (x.forward hn consumer) (fuel l r) u =
      ((built_for x y).p.foldl consumer u,0) := x.dispatch hn y.walk consumer u

namespace InPlace

def build_from (e : Pairing n k) (x : Table n) (hx : x = completeTable k (raw e))
    (y : Execution.Built (Paired (donors n k (pairing_bound e))) (lab p T : Op n m g) ε w G d l r) :
    Execution.Built (Paired e) (lab p T : Op n m g) ε w G d l r :=
  built_for (fromTable e x hx) y

def build_pairs (e : Pairing n k)
    (y : Execution.Built (Paired (donors n k (pairing_bound e))) (lab p T : Op n m g) ε w G d l r) :
    Execution.Built (Paired e) (lab p T : Op n m g) ε w G d l r :=
  build_from e (completeTable k (raw e)) rfl y

theorem prepare_and_restore (hn : n ≤ 2^b)
    (x : Table n) (hx : x = completeTable k (raw e)) :
    let z := build_pairs e y
    (restored k x).line = raw e ∧ probes k (raw e) ≤ 9*n ∧
      (y.p.map portTime).sum ≤ y.p.length*perGate ∧ memory b ≤ words*(b+1) ∧
      ∀ B j, Uniform.Stream.Cursor.dispatch B z.walk.code j =
        (Uniform.Stream.Cursor.dispatch B y.walk.code j).map ((fromTable e x hx).changeGate hn) := by
  subst x
  exact ⟨restored_eq e,probes_le e,time_total _,memory_le _,built_access _ y hn⟩

end InPlace
end CoulombDynamics.Workspace.Borrow.Listing
