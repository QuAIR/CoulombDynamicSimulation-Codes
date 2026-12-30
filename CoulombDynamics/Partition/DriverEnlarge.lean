module

public import CoulombDynamics.Partition.TreeSolver

/-!
# Reserving a common larger polynomial for the gate list and its descriptions
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Driver

open Execution ColorWord Schedule Dispatch.Costs CoulombDynamics.Uniform
open scoped Classical Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 640000

variable {n N Q P S w H m g : ℕ} {leaf u : Overhead} {σ V : Type}

variable (C : Driver leaf N Q P H m g w) (hS : 0 < S) (hs : S ≤ 2*N)
    (hv : budget leaf H ≤ u H)

def extraScratch : (C.bank hS hs).Aux ↪ Extra u H S :=
  reserve ((C.top hS hs).fits.memory.trans ((C.top_volume S).trans (Nat.mul_le_mul_left S hv)))

def enlarged : Program (Registers u H S w m g) :=
  Program.onWires (Procedure.wires (C.extraScratch hS hs hv)) (C.bank hS hs).program

theorem enlarged_length : (C.enlarged hS hs hv).length ≤ S * u H := by
  rw [enlarged,Program.length_onWires]
  exact (C.top hS hs).fits.length.trans ((C.top_volume S).trans (Nat.mul_le_mul_left S hv))

theorem enlarged_depth : RunsIn (C.enlarged hS hs hv) (3^(treeDepth Q N+1) * u H) :=
  Instances.runs (mapped_depth (C.top hS hs).fits (C.extraScratch hS hs hv)
    ((C.top_depth S).trans (Nat.mul_le_mul_left _ hv)))

theorem enlarged_idle : Sends (C.enlarged hS hs hv) 0 0 :=
  Instances.sends ((C.top hS hs).idle.onWires (C.extraScratch hS hs hv))

theorem enlarged_sourced (h : Program.Sourced C.table) : Program.Sourced (C.enlarged hS hs hv) :=
  Program.Sourced.onWires ((C.top hS hs).source h) _

def enlarged_walk : Walk S (u H) (u H) (C.enlarged hS hs hv) :=
  ((C.top hS hs).trace.asWalk (C.top_stack.trans hv)
    ((C.top_volume S).trans (Nat.mul_le_mul (Nat.le_succ _) hv))).onWires
      (Procedure.wires (C.extraScratch hS hs hv))

variable {C : Driver leaf N Q P H m g w} {D : System n m g N w σ V} {ξ T : ℝ}

theorem Conditions.enlarged_output (e : C.Conditions D ξ T) (hS : 0 < S) (hs : S ≤ 2*N)
    (hv : budget leaf H ≤ u H) (p : Span V) (hp : D.Valid p Q P ξ T) (hfit : p.slots N ≤ S) :
    ‖Program.eval (C.enlarged hS hs hv) * encode (D.rootInput p u H hp.fits hfit) -
      encode (D.rootInput p u H hp.fits hfit) * D.target p T‖ ≤
        (u H : ℝ)*(N : ℝ)^2*Real.exp (-(Q:ℝ)/4) := by
  have ht : Solves D Q P S ξ T (C.bank hS hs) (error N Q (layout Q N S)) :=
    e.acts (Geometry.window C.order_pos hs) hS hs
  have hu : (C.bank hS hs).Acts (D.encodeAt p hp.fits hfit) (D.target p T)
      (error N Q (layout Q N S)) := Solves.one D p hp hfit ht
  have hb : error N Q (layout Q N S) ≤ (u H : ℝ)*(N : ℝ)^2*Real.exp (-(Q:ℝ)/4) :=
    (C.error_bound S).trans (by gcongr)
  exact Instances.error (reservation hu (C.extraScratch hS hs hv) hb)

end CoulombDynamics.Partition.Window.Driver
