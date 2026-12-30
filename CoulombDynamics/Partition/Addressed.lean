module

public import CoulombDynamics.Partition.MacroIssue
public import CoulombDynamics.Partition.Printed

/-!
# Fixed recursive factory for the physical partition program

The conclusion is about the specified numerical printer. The walk in
the interface certifies its work and is not supplied to the printer.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Window

open Execution ColorWord Dispatch.Costs CoulombDynamics.Uniform
open scoped Matrix.Norms.L2Operator Classical
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

def Addressed (leaf u : Overhead) : Prop :=
  ∀ {N Q P H m g w S : ℕ} (C : Driver leaf N Q P H m g w), 1 ≤ S → S ≤ 2*N →
    let a := C.resolve u S
    (Program.Sourced C.table → Program.Sourced a) ∧
    (Program.Printable (leaf H) C.table → Program.Printable (u H) a) ∧
    (∃ x : Walk S (u H) (u H) a, C.issue u S =
      Stream.Cursor.dispatch (Walk.radix S (u H)) x.code) ∧
    a.length ≤ S * u H ∧
    RunsIn a (3^(treeDepth Q N+1) * u H) ∧ Sends a 0 0 ∧
    ∀ {n : ℕ} {σ V : Type} (D : System n m g N w σ V) {ξ T : ℝ},
      0 ≤ ξ → ξ ≤ 1 / 256 → 0 ≤ T → T ≤ step Q →
      Ready D Q P ξ T (Real.exp (-(Q:ℝ)/4)) C.table →
      ∀ (p : Span V) (h : D.Valid p Q P ξ T) (hS : p.slots N ≤ S),
      ‖Program.eval a * encode (D.rootInput p u H h.fits hS) -
        encode (D.rootInput p u H h.fits hS) * D.target p T‖ ≤
        (u H : ℝ) * (N:ℝ)^2 * Real.exp (-(Q:ℝ)/4)

namespace Addressed

variable {leaf u : Overhead} {N Q P H m g w S : ℕ}

theorem printed (h : Addressed leaf u) : Printed leaf u := by
  intro N Q P H m g w S hQ hw hw' hN hN' hS hs hm hg hP hP' q hq h₀
  have hk : 2*N < 2^w := hN'.trans_lt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (show Q < w from hw))
  let a : Room N Q P w H := ⟨⟨hQ,by omega,hN,hk⟩,hN',hP',hw'⟩
  let C : Driver leaf N Q P H m g w := ⟨a,hm,hg,hP,q,hq,Instances.sends h₀⟩
  obtain ⟨hsr,hp,⟨x,_⟩,hr⟩ := h C hS hs
  exact ⟨C.resolve u S,hsr,hp,⟨x⟩,hr⟩

open Stream.Cursor

theorem controller (h : Addressed leaf u) (C : Driver leaf N Q P H m g w)
    (hS : 1 ≤ S) (hs : S ≤ 2*N) {β : Type}
    (consume : β → Gate (Registers u H S w m g) → β) (b : β) :
    C.run u S consume (Walk.fuel S (u H)) b = ((C.resolve u S).foldl consume b,0) ∧
    (∃ a ≤ 2*((S+1)*u H) + (C.resolve u S).length, ∀ j,
      (C.run u S consume j b).2 ≠ 0 ↔ j < a) ∧
    (∀ j, (C.run u S consume j b).2 < 2^Walk.cursorBits S (u H) (u H)) ∧
    (∀ k, Within (u H) (u H) (C.issue u S k)) := by
  obtain ⟨x,hx⟩ := (h C hS hs).2.2.1
  simp only [Driver.run_eq hx]
  refine ⟨x.feed_eq consume b,⟨x.activeSteps,x.activeSteps_le,x.active_iff consume b⟩,
    x.feed_bank consume b,?_⟩
  rw [hx]
  exact x.per_dispatch

end Addressed
end CoulombDynamics.Partition.Window
