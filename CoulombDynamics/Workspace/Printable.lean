module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.PrintPhase
public import CoulombDynamics.Workspace.Cache

/-!
# Fixed pulse widths for scans, caches and immutable constants
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace

open Execution

variable {I D : Type} {w c : ℕ} [Fintype I] [Address I]

namespace Scan

theorem lookup_printable (e : I ↪ Word w) {p : I → Code D}
    (h : ∀ i, Code.Printable c (p i)) : Code.Printable (c+1) (lookup e p) :=
  sweep_printable _ fun i => Borrow.onEqual_printable (h i) _

theorem exchange_printable (D : Type) [Fintype D] [Address D] : Code.Printable 1 (exchange D) := by
  have h : Code.Printable 1 (clone D) := load_printable _
  exact (h.append (h.onWires _)).append h

theorem swapTable_printable (e : I ↪ Word w) (D : Type) [Fintype D] [Address D] :
    Code.Printable 2 (swapTable e D) :=
  lookup_printable e (fun _ => (exchange_printable _).onWires _)

theorem readClassical_printable [Fintype D] [Address D] (e : I ↪ Word w) (f : I → Bits D) :
    Code.Printable 2 (readClassical e f) :=
  lookup_printable e (fun _ => (load_printable _).onWires _)

end Scan

namespace Cache

theorem gather_printable (e : I ↪ Word w) (D : Type) [Fintype D] [Address D] (L : ℕ) :
    Code.Printable 2 (gather e D L) :=
  .flatMap _ (fun _ => (Scan.swapTable_printable e D).onWires _)

theorem classical_printable [Fintype D] [Address D] (e : I ↪ Word w) (f : I → Bits D) (L : ℕ) :
    Code.Printable 2 (classical e f L) :=
  .flatMap _ (fun _ => (Scan.readClassical_printable e f).onWires _)

end Cache

end CoulombDynamics.Workspace
