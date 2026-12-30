module

public import CoulombDynamics.Workspace.Borrow.LineAccess
public import CoulombDynamics.Execution.Built

/-!
# Numbering an implemented circuit using a prescribed line order

The program, visit certificate and physical error use precisely the
same relabeling. Each data port needs only one read of the supplied
order. The canonical construction itself is independent of this order.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Listing

open Execution Model CoulombDynamics.FinalTime

variable {n k m g w d l r b : ℕ} {p : Parameters} {T ε G : ℝ} {e : Pairing n k}

def built (hk : 2*k ≤ n) (ord : Fin n ↪ Fin n)
    (x : Execution.Built (Paired (donors n k hk)) (lab p T : Op n m g) ε w G d l r) :
    Execution.Built (Paired (read hk ord)) (lab p T : Op n m g) ε w G d l r :=
  ⟨mapProgram k ord x.p,clean hk ord x.clean,by rw [length]; exact x.length,
    run k ord x.depth,map_printable k ord x.printable,relabel k ord x.walk⟩

def built_for (x : LineOrder e)
    (y : Execution.Built (Paired (donors n k (pairing_bound e))) (lab p T : Op n m g) ε w G d l r) :
    Execution.Built (Paired e) (lab p T : Op n m g) ε w G d l r :=
  let z := built (pairing_bound e) x.labels y
  ⟨z.p,by simpa only [x.read_eq] using z.clean,z.length,z.depth,z.printable,z.walk⟩

theorem built_for_program (x : LineOrder e)
    (y : Execution.Built (Paired (donors n k (pairing_bound e))) (lab p T : Op n m g) ε w G d l r) :
    (built_for x y).p = mapProgram k x.labels y.p := rfl

end CoulombDynamics.Workspace.Borrow.Listing
