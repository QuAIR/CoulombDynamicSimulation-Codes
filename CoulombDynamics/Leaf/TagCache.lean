module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.TagAddress
public import CoulombDynamics.Leaf.CachePass
public import CoulombDynamics.Workspace.LabelTable

/-!
# Labelled cache access without materializing the table

The caller supplies the two small row generators. The outer loop
ranges over cache slots in reverse order. Only a single addressed row
is needed for each invocation of the inner loop.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Uniform
open CoulombDynamics.Workspace

namespace TagWalk

variable {I D : Type} [Fintype I] [Address I] [Fintype D] [Address D] {w k : ℕ}

def gatherRow (e : I ↪ Word w) (D : Type) [Fintype D] [Address D] (i : I) :
    Code.Labelled 2 (Scan.visit e (Scan.swapOne D) i) :=
  Borrow.onEqual_labelled ((Scan.exchange_labelled D).onWires (Scan.target D i)) (e i)

def constantRow (a : Word w) (x : Bits D) :
    Code.Labelled 2 (Borrow.onEqual (Scan.addConstant x) a) :=
  Borrow.onEqual_labelled ((load_labelled _).onWires (Scan.classicalPort D)) a

def gatherAnnotation (e : I ↪ Word w) (D : Type) [Fintype D] [Address D] (L : ℕ)
    (h : k = Fintype.card I)
    (a : ∀ i : Fin k, Code.Labelled 2
      (Scan.visit e (Scan.swapOne D) ((Address.number I).symm (Fin.cast h i)))) :
    Uniform.Annotated 2 (Cache.gatherStream e D L) :=
  let row := rows (Scan.visit e (Scan.swapOne D)) h a
  Uniform.Annotated.loop (n:=L)
    (f:=fun i => (Cache.scans e (Scan.swapOne D)).embed (Cache.withTable i.rev))
    fun i => row.onWires (Cache.withTable i.rev)

def sourceAnnotation (e : I ↪ Word w) (f : I → Bits D) (L : ℕ) (h : k = Fintype.card I)
    (a : ∀ i : Fin k, Code.Labelled 2
      (Scan.visit e (fun j => Scan.addConstant (f j)) ((Address.number I).symm (Fin.cast h i)))) :
    Uniform.Annotated 2 (Cache.classicalStream e f L) :=
  let row := rows (Scan.visit e (fun j => Scan.addConstant (f j))) h a
  Uniform.Annotated.loop (n:=L)
    (f:=fun i => (Cache.scans e (fun j => Scan.addConstant (f j))).embed (Cache.slot i.rev))
    fun i => row.onWires (Cache.slot i.rev)

def quantum (e : I ↪ Word w) (D : Type) [Fintype D] [Address D] (L : ℕ)
    (h : k = Fintype.card I)
    (a : ∀ i : Fin k, Code.Labelled 2
      (Scan.visit e (Scan.swapOne D) ((Address.number I).symm (Fin.cast h i)))) :
    TagWalk (Fintype.card I) (Pass.quantumRate w (Fintype.card D) L) 2 2 (Cache.gather e D L) :=
  ⟨(Pass.quantum e D L).walk,gatherAnnotation e D L h a⟩

def source (e : I ↪ Word w) (f : I → Bits D) (L : ℕ) (h : k = Fintype.card I)
    (a : ∀ i : Fin k, Code.Labelled 2
      (Scan.visit e (fun j => Scan.addConstant (f j)) ((Address.number I).symm (Fin.cast h i)))) :
    TagWalk (Fintype.card I) (Pass.sourceRate w (Fintype.card D) L) 2 2 (Cache.classical e f L) :=
  ⟨(Pass.source e f L).walk,sourceAnnotation e f L h a⟩

end TagWalk
end CoulombDynamics.Leaf
