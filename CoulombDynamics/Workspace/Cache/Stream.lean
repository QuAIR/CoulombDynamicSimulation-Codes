module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Cache
public import CoulombDynamics.Uniform.Control

/-!
# Streaming a finite table through all cache ports
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Cache

open Execution Borrow Scan

open scoped Classical

variable {I D : Type} {w L : ℕ}

open CoulombDynamics.Uniform

variable {A : Type} [Fintype I] [Address I] [Fintype D] [Address D] {v : ℕ}

def scans (e : I ↪ Word w) (f : I → Code A) : Stream (Instruction (Port A w)) :=
  Stream.ordered (Address.entries _) fun i => Stream.leaf (Scan.visit e f i)

@[simp] theorem emit_scans (e : I ↪ Word w) (f : I → Code A) :
    (scans e f).emit = lookup e f := by
  rw [scans,Stream.emit_ordered]
  rfl

theorem bound_scans (e : I ↪ Word w) (f : I → Code A) (h : ∀ i, (f i).length ≤ v) :
    (scans e f).Bound (10*w+2+5*v) 1 (Fintype.card I+1) := by
  have hx (i : I) : (Scan.visit e f i).length ≤ 10*w+2+5*v := by
    refine (onEqual_length _ _).trans ?_
    gcongr
    exact h _
  simpa only [scans,Address.length,Nat.mul_one] using
    (Stream.Bound.ordered (f:=fun i => Stream.leaf (Scan.visit e f i)) (Address.entries _)
      (fun i => Stream.Bound.leaf (hx i)))

def gatherStream (e : I ↪ Word w) (D : Type) [Fintype D] [Address D] (L : ℕ) :
    Stream (Instruction ((I × D) ⊕ Slots D w L)) :=
  Stream.down L fun i => (scans e (swapOne D)).embed (withTable i)

def classicalStream (e : I ↪ Word w) (f : I → Bits D) (L : ℕ) :
    Stream (Instruction (Slots D w L)) :=
  Stream.down L fun i => (scans e (fun j => addConstant (f j))).embed (slot i)

@[simp] theorem emit_gather (e : I ↪ Word w) (D : Type) [Fintype D] [Address D] (L : ℕ) :
    (gatherStream e D L).emit = gather e D L := by
  simp only [gatherStream,Stream.emit_down,Stream.emit_embed,emit_scans,gather,swapTable]

@[simp] theorem emit_classical (e : I ↪ Word w) (f : I → Bits D) (L : ℕ) :
    (classicalStream e f L).emit = classical e f L := by
  simp only [classicalStream,Stream.emit_down,Stream.emit_embed,emit_scans,classical,readClassical]

theorem bound_gather (e : I ↪ Word w) (D : Type) [Fintype D] [Address D] (L : ℕ) :
    (gatherStream e D L).Bound (10*w+2+5*(3*Fintype.card D)) 2 (L*(Fintype.card I+1)+1) :=
  Stream.Bound.down fun i =>
    (bound_scans e _ (fun j => (swapOne_length j).le)).embed (withTable i)

theorem bound_classical (e : I ↪ Word w) (f : I → Bits D) (L : ℕ) :
    (classicalStream e f L).Bound (10*w+2+5*Fintype.card D) 2 (L*(Fintype.card I+1)+1) :=
  Stream.Bound.down fun i =>
    (bound_scans e _ (fun j => (length_addConstant (f j)).le)).embed (slot i)

end CoulombDynamics.Workspace.Cache
