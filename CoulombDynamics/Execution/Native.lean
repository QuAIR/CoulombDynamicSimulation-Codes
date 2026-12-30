module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Execution.Gate
public import QuantumAlg.Core.Base.Gate.Placement.Construction
public import QuantumAlg.Core.Algorithm.Unitary.Owned
public import QuantumAlg.Core.Base.UnitaryCircuit.Size
-- Definitional reduction of the public constructors and their public observers
-- uses bodies hidden behind the upstream module boundary.
import all QuantumAlg.Core.Base.UnitaryCircuit

/-!
# Native execution in Lean-QuantumAlg

The register contains the actual physical wires, even the ones holding
illegal codes and scratch data. The native gate language has one cost
coordinate, and its oracle language is empty.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution.Native

open QuantumAlg
open Matrix

def model : GateModel where
  Token := Token
  Coordinate := Unit
  coordinateDecidableEq := inferInstance
  signature a := .qubits a.width
  operator a := ⟨a.matrix, a.unitary⟩
  coordinate _ := ()

abbrev layout (w : ℕ) := (QuantumSignature.qubits w).canonicalPlacement.layout

variable {w : ℕ}

def application (a : Gate (Fin w)) : GateModel.Application model (layout w) :=
  GateModel.Application.ofPositions model a.token (layout w) a.wires (fun _ => rfl)

theorem application_rest (a : Gate (Fin w)) (x y : Bits (Fin w)) :
    ((application a).embedding.splitBasis x).2 = ((application a).embedding.splitBasis y).2 ↔
      rest a.wires x = rest a.wires y := by
  rw [rest_eq_iff]
  constructor
  · intro h i hi
    have hv : i ∈ (application a).embedding.selectionᶜ := by
      rw [Finset.mem_compl]
      intro hv
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hv
      exact hi ⟨j,hj⟩
    exact congrFun h ⟨i,hv⟩
  · intro h
    funext i
    apply h i.val
    rintro ⟨j,hj⟩
    exact (Finset.mem_compl.mp i.property)
      (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,hj⟩)

theorem application_matrix (a : Gate (Fin w)) :
    (application a).operator.val = a.eval := by
  apply Matrix.ext
  intro x y
  rw [GateModel.Application.application_operator_entry]
  let X : Bits (Fin w) := x
  let Y : Bits (Fin w) := y
  change a.token.matrix (X ∘ a.wires) (Y ∘ a.wires) * (if
    ((application a).embedding.splitBasis X).2 = ((application a).embedding.splitBasis Y).2
    then 1 else 0) = place a.wires a.token.matrix X Y
  simp only [place_apply, application_rest]

abbrev Word (w : ℕ) := UnitaryCircuit model OracleModel.empty (layout w)

def circuit : Program (Fin w) → Word w
  | [] => .identity model .empty (layout w)
  | a :: p => .seq (.native (application a)) (circuit p)

def event : Resource.Event (.quantum model OracleModel.empty) := .gate ()

def budget (k : ℕ) : ResourcePool (.quantum model OracleModel.empty) :=
  ResourcePool.singleton event k

theorem semantics (p : Program (Fin w)) (env : OracleModel.empty.Interpretation) :
    ((circuit p).matrix env).val = Program.eval p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change ((circuit p).matrix env).val * (application a).operator.val = _
    rw [ih, application_matrix]
    rfl

theorem events (p : Program (Fin w)) : (circuit p).eventCost = budget p.length := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change budget 1 + (circuit p).eventCost = _
    rw [ih, List.length_cons]
    simp [budget, ResourcePool.singleton, Multiset.replicate_succ]

theorem time (p : Program (Fin w)) :
    (circuit p).evaluatedEventDepth (fun _ => 1) = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change 1 + (circuit p).evaluatedEventDepth (fun _ => 1) = _
    rw [ih, List.length_cons, Nat.add_comm]

theorem size (p : Program (Fin w)) : (circuit p).size = 2 * p.length + 1 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change 1 + 1 + (circuit p).size = _
    rw [List.length_cons, ih]
    omega

/-- A complete physical target, supplied independently of the gate list.
Restricted approximation to the Coulomb evolution is a separate statement
about this operator on the valid, clean input subspace. -/
def specification (A : Operator (Fin w)) (hA : A ∈ unitaryGroup _ ℂ) (k : ℕ) :=
  UnitaryExecution.Owned.problem (layout := layout w) (fun _ => ⟨A,hA⟩)
    (budget k) k (2 * k + 3)

theorem solves (p : Program (Fin w)) (A : Operator (Fin w)) (hA : A ∈ unitaryGroup _ ℂ)
    (h : Program.eval p = A) :
    Algorithm.Solves (UnitaryExecution.Owned.algorithm (circuit p))
      (specification A hA p.length) := by
  apply UnitaryExecution.Owned.main
  · exact fun env => Subtype.ext ((semantics p env).trans h)
  · exact (events p).le
  · exact (time p).le
  · rw [size]
    omega

def physical {W : Type} [Fintype W] [Address W] (p : Program W) : Program (Fin (Fintype.card W)) :=
  Program.onWires (Address.number W).toEmbedding p

@[simp] theorem length_physical {W : Type} [Fintype W] [Address W] (p : Program W) :
    (physical p).length = p.length := Program.length_onWires _ _

/-- The same physical execution for arbitrary finite wire names. -/
theorem named_solves {W : Type} [Fintype W] [Address W] [DecidableEq W] (p : Program W)
    (A : Operator W) (hA : A ∈ unitaryGroup _ ℂ) (h : Program.eval p = A) :
    Algorithm.Solves (UnitaryExecution.Owned.algorithm (circuit (physical p)))
      (specification (place (Address.number W).toEmbedding A)
        (place_unitary _ hA) p.length) := by
  have e : Program.eval (physical p) = place (Address.number W).toEmbedding A := by
    rw [physical, Program.eval_onWires, h]
  simpa only [length_physical] using solves (physical p) _ (place_unitary _ hA) e

end CoulombDynamics.Execution.Native
