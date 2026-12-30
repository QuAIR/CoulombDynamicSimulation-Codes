module

public import CoulombDynamics.Uniform.Stream.StackFinish

/-!
# A source port followed by two evaluations in the finite register bank

The count below includes all postorder actions and fixed-point
divisions. Clamping and reduction modulo the turn period are the
two final integer operations on the returned fixed-point words.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform

open Execution Rotation Rotation.Interpreter Stream.Cursor

variable {W : Type} {w : ℕ}

namespace Rotation.Interpreter.Bank

def render (w b : ℕ) (s : Source W) : Entry W b :=
  let a := Script.budget b (4*w+8)
  let mass := readFixed a (bits (b+1)) s.2.mass
  let angle := readFixed a (b+4) (angleScript b s.2.angle s.2.piScale)
  (s.1,⟨⟨min mass.toNat (2^bits (b+1)),Nat.lt_succ_of_le (min_le_right _ _)⟩,
    ticks (b+4) angle⟩)

theorem render_eq {s : Source W} (h : Admitted w s) (b : ℕ) :
    render w b s = Interpreter.render b s := by
  simp only [render,Interpreter.render,readFixed_eq (Script.within h.1 b).1,
    readFixed_eq (Script.within h.1 b).2]

theorem generate_eq {s : Source W} (h : Admitted w s) (b : ℕ) :
    render w b s = generate b s := (render_eq h b).trans (Interpreter.render_eq b s)

def bill (b : ℕ) (s : Source W) :=
  ((s.2.mass.emit.map charge).sum + Machine.instructions quotient 1) +
  (((angleScript b s.2.angle s.2.piScale).emit.map charge).sum +
    Machine.instructions quotient 1) + 2

def price (b w : ℕ) := 2*((Script.budget b (4*w+8)+1)*feeFixed) + 2

theorem bill_le {s : Source W} (h : Admitted w s) (b : ℕ) :
    bill b s ≤ price b w := by
  rw [price,two_mul]
  exact Nat.add_le_add_right (Nat.add_le_add (costs_fixed (Script.within h.1 b).1).1
    (costs_fixed (Script.within h.1 b).2).1) 2

theorem bill_sum {t : List (Source W)} (h : ∀ s ∈ t, Admitted w s) (b : ℕ) :
    (t.map (bill b)).sum ≤ t.length*price b w := by
  induction t with
  | nil => simp
  | cons s t ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ (price b w)]
    exact Nat.add_le_add (bill_le (h _ List.mem_cons_self) b)
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem dispatch_eq {x : Dispatch (Source W)} (h : ∀ s ∈ x.out, Admitted w s) (b : ℕ) :
    x.map (render w b) = x.map (Interpreter.render b) := by
  unfold Dispatch.map
  cases hs : x.out with
  | none => rfl
  | some s => simp only [Option.map_some,render_eq (h s hs) b]

end Rotation.Interpreter.Bank

namespace Marked

variable {n r d : ℕ} {p : Program W} (y : Walk n r d p) (x : Marked w y.code) (b : ℕ)

def bankPort : Stream.Port (x.tapeWalk y b).code where
  ask B rev z := ((x.packetPort y).ask B rev z).map (Bank.render w b)
  correct B rev z := (Bank.dispatch_eq (x.packet_price y B rev z) b).trans
    ((x.tapePort y b).correct B rev z)

theorem bank_output {β : Type} (consume : β → Entry W b → β) (u : β) :
    (x.bankPort y b).run (Walk.radix n r) consume (Walk.fuel n r) u =
      ((x.tape y b).foldl consume u,0) :=
  (Stream.Port.controller (x.tapeWalk y b) _ consume u).1

theorem bank_work :
    ((x.sources y).map (Bank.bill b)).sum ≤ p.length*Bank.price b w :=
  (Bank.bill_sum (x.packet_bounds y) b).trans_eq (by rw [x.packet_length y])

end Marked

end CoulombDynamics.Uniform
