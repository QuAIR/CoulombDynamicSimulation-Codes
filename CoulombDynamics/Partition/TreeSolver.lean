module

public import CoulombDynamics.Partition.DriverProof
public import CoulombDynamics.Partition.DriverTop
public import CoulombDynamics.Partition.SingleBank

/-!
# The physical, streamed partition tree with a singleton caller interface
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open Execution ColorWord Schedule Dispatch.Costs CoulombDynamics.Uniform
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 640000

variable {n N Q P S w H m g d warm W : ℕ} {leaf : Overhead} {J σ V : Type}

namespace Driver

variable {C : Driver leaf N Q P H m g w} {D : System n m g N w σ V} {ξ T : ℝ}

theorem error_bound (C : Driver leaf N Q P H m g w) (S : ℕ) :
    error N Q (layout Q N S) ≤ (budget leaf H : ℝ)*(N : ℝ)^2*Real.exp (-(Q:ℝ)/4) := by
  have ha : stepError 1 Q ≤ budget leaf H :=
    ((stepError 1).monotone C.room.Qle).trans (Nat.le_add_left ..)
  refine (Schedule.error_quadratic C.order_pos C.room.records (le_refl (treeDepth Q N)) 1).trans ?_
  gcongr

theorem reservation {X Y α : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype α] [DecidableEq α]
    {a : Procedure X} {e : α ↪ Bits X} {U : Matrix α α ℂ} {ε δ : ℝ}
    (h : a.Acts e U ε) (r : a.Aux ↪ Y) (hδ : ε ≤ δ) :
    ‖Program.eval (Program.onWires (Procedure.wires r) a.program) *
      encode (e.trans (pad X Y)) - encode (e.trans (pad X Y)) * U‖ ≤ δ :=
  ((h.onWires r).operator h.nonneg).trans hδ

theorem Conditions.output (e : C.Conditions D ξ T) (hS : 0 < S) (hs : S ≤ 2*N)
    (p : Span V) (hp : D.Valid p Q P ξ T) (hfit : p.slots N ≤ S) :
    ‖Program.eval (C.program hS hs) * encode (D.rootInput p (budget leaf) H hp.fits hfit) -
      encode (D.rootInput p (budget leaf) H hp.fits hfit) * D.target p T‖ ≤
        (budget leaf H : ℝ)*(N : ℝ)^2*Real.exp (-(Q:ℝ)/4) := by
  have ht : Solves D Q P S ξ T (C.bank hS hs) (error N Q (layout Q N S)) :=
    e.acts (Geometry.window C.order_pos hs) hS hs
  have hu : (C.bank hS hs).Acts (D.encodeAt p hp.fits hfit) (D.target p T)
      (error N Q (layout Q N S)) := Solves.one D p hp hfit ht
  exact Instances.error (reservation hu (C.scratch hS hs) (C.error_bound S))

theorem streams (leaf : Overhead) : Streams leaf (budget leaf) := by
  intro N Q P H m g w S hQ hw hw' hN hN' hS hs hm hg hP hP' q hq h₀
  have hk : 2*N < 2^w := hN'.trans_lt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (show Q < w from hw))
  let a : Room N Q P w H := ⟨⟨hQ,by omega,hN,hk⟩,hN',hP',hw'⟩
  let C : Driver leaf N Q P H m g w := ⟨a,hm,hg,hP,q,hq,Instances.sends h₀⟩
  refine ⟨C.program hS hs,C.program_sourced hS hs,⟨C.program_walk hS hs⟩,C.program_length hS hs,
    Instances.runs (C.program_depth hS hs),Instances.sends (C.program_idle hS hs),?_⟩
  intro n σ V D ξ T hξ hξ' hT ht hready p hp hfit
  have e : C.Conditions D ξ T := ⟨hξ,hξ',hT,ht,hready⟩
  exact Instances.error (e.output hS hs p hp hfit)

end Driver

/-- One definite list of native gates works for all encodings fitting the
specified physical window. Its schedule can be emitted incrementally. -/
theorem tree_solver (leaf : Overhead) : ∃ u, Streams leaf u :=
  ⟨Driver.budget leaf,Driver.streams leaf⟩

theorem tree_drives (leaf : Overhead) : Drives leaf (Driver.budget leaf) :=
  Streams.drives (Driver.streams leaf)

end CoulombDynamics.Partition.Window
