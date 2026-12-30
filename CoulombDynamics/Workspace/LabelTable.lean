module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.LabelArithmetic
public import CoulombDynamics.Workspace.Cache

/-!
# Integer descriptions for scans, caches and immutable constants
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace

open Execution

variable {I D : Type} {w c : ℕ} [Fintype I] [Address I]

namespace Scan

def lookup_labelled (e : I ↪ Word w) {p : I → Code D}
    (h : ∀ i, Code.Labelled c (p i)) : Code.Labelled (c+1) (lookup e p) :=
  sweep_labelled _ fun i => Borrow.onEqual_labelled (h i) _

def exchange_labelled (D : Type) [Fintype D] [Address D] : Code.Labelled 1 (exchange D) := by
  let h : Code.Labelled 1 (clone D) := load_labelled _
  exact (h.append (h.onWires _)).append h

def swapTable_labelled (e : I ↪ Word w) (D : Type) [Fintype D] [Address D] :
    Code.Labelled 2 (swapTable e D) :=
  lookup_labelled e (fun _ => (exchange_labelled _).onWires _)

def readClassical_labelled [Fintype D] [Address D] (e : I ↪ Word w) (f : I → Bits D) :
    Code.Labelled 2 (readClassical e f) :=
  lookup_labelled e (fun _ => (load_labelled _).onWires _)

end Scan

namespace Cache

def gather_labelled (e : I ↪ Word w) (D : Type) [Fintype D] [Address D] (L : ℕ) :
    Code.Labelled 2 (gather e D L) :=
  .flatMap _ (fun _ => (Scan.swapTable_labelled e D).onWires _)

def classical_labelled [Fintype D] [Address D] (e : I ↪ Word w) (f : I → Bits D) (L : ℕ) :
    Code.Labelled 2 (classical e f L) :=
  .flatMap _ (fun _ => (Scan.readClassical_labelled e f).onWires _)

end Cache

end CoulombDynamics.Workspace
