module

public import CoulombDynamics.Leaf.PolynomialFile
public import CoulombDynamics.Leaf.DirectBudget
public import CoulombDynamics.Leaf.PolynomialWindow

/-!
# Common accounting for scan and window images

The same polynomial family controls the numerical evaluator file
and the replay used in both labelled leaf constructions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open CoulombDynamics.Execution CoulombDynamics.Leaf.Formula
open CoulombDynamics.Partition CoulombDynamics.Leaf.Rates
open Precision

namespace Branch

def archiveCost (D H q b d s R a c l J : ℕ) :=
  Timer.File.expense D q (precision H) (Tape.readCost (span H) 1) (bodyCost H q b d s R a c J)
    (initCost H c) (endCost H l s) s

def WindowData.archiveCost (D H q b d s R w J : ℕ) :=
  Branch.archiveCost D H q b d s R (WindowData.headerCost R)
    (WindowData.readCost H R q w) (WindowData.writeCost H R q w) J

end Branch

namespace BoundedBy
variable {X : Type*} {K : X → ℕ}

def branch_archiveCost {D H q b d s R a c l J : X → ℕ}
    (hD : BoundedBy K D) (hH : BoundedBy K H) (hq : BoundedBy K q) (hb : BoundedBy K b)
    (hd : BoundedBy K d) (hs : BoundedBy K s) (hR : BoundedBy K R) (ha : BoundedBy K a)
    (hc : BoundedBy K c) (hl : BoundedBy K l) (hJ : BoundedBy K J) :
    BoundedBy K (fun x => Branch.archiveCost (D x) (H x) (q x) (b x) (d x) (s x) (R x) (a x) (c x)
      (l x) (J x)) :=
  file_expense hD hq (branch_precision hH) (tape_readCost (branch_span hH) (const 1))
    (branch_bodyCost hH hq hb hd hs hR ha hc hJ) (branch_initCost hH hc) (branch_endCost hH hl hs)
    hs

def branch_windowArchive {D H q b d s R w J : X → ℕ}
    (hD : BoundedBy K D) (hH : BoundedBy K H) (hq : BoundedBy K q) (hb : BoundedBy K b)
    (hd : BoundedBy K d) (hs : BoundedBy K s) (hR : BoundedBy K R) (hw : BoundedBy K w)
    (hJ : BoundedBy K J) :
    BoundedBy K (fun x => Branch.WindowData.archiveCost (D x) (H x) (q x) (b x) (d x) (s x) (R x) (w x)
      (J x)) :=
  branch_archiveCost hD hH hq hb hd hs hR (branch_WindowData_headerCost hR)
    (branch_WindowData_readCost hH hR hq hw) (branch_WindowData_writeCost hH hR hq hw) hJ

end BoundedBy

open BoundedBy

namespace WindowSpec.Load

def archiveBound : BoundedBy H (fun x =>
    Branch.WindowData.archiveCost x.portSize (internal x.Q x.q x.H) x.q x.b (clock x.Q x.H)
      (ticket x.Q x.q) x.R x.w (bandsNeeded x.n x.m)) := by
  have hq := (input H).mono order
  have hQ := (input H).mono accuracy
  exact branch_windowArchive port_bound (internal_bound hQ hq) hq ((input H).mono samples)
    (clock_bound hQ) (ticket_bound hQ hq) ((input H).mono width) ((input H).mono roster)
    (bands particles cutoff)

end WindowSpec.Load

namespace Direct.Job

def archiveBound : BoundedBy H (fun x =>
    Branch.archiveCost (Fintype.card x.fields) x.K x.q x.b x.d x.s x.R (x.K+1) 1
      (Branch.storeCost x.K 1+1) (bandsNeeded x.n x.m)) :=
  branch_archiveCost field_bound hK hq hb hd hs hR (hK.add (const 1)) (const 1)
    ((branch_storeCost hK (const 1)).add (const 1)) (bands particles cutoff)

end Direct.Job

def archiveBudget : Overhead :=
  WindowSpec.Load.archiveBound.val.add Direct.Job.archiveBound.val

end CoulombDynamics.Leaf
