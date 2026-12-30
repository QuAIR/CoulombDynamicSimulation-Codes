module

public import CoulombDynamics.Endpoints.Maker.Delivery
public import CoulombDynamics.Uniform.Stream.BankRates

/-!
# Controller work, bounded registers and the physical error in a single execution
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Maker.Circuit

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Rotation Rotation.Interpreter Builder

variable {n m g C w d L : ℕ} {p : Parameters} {S : (Config n m g → ℂ) → Prop}
    {A : Op n m g} {T ε : ℝ} {r : Overhead} {v : Mode}
    (x : Circuit S A ε w v p T r L d)

def expense (r : Overhead) : Overhead :=
  Walk.price r r + r*Bank.work (precision r) r

theorem charged (hi : Instance p n m C T ε) (hL : budgetLog n m T ε ≤ L) :
    let b := operationBits r L+1
    ((x.tapeWalk b).load:ℝ) + ((x.sources.map (Bank.bill b)).sum:ℝ) ≤
      v.scans n * gateBound (expense r L) n m p T := by
  let b := operationBits r L+1
  have ht := (x.tape_account b (account x hi hL)).combined
  have hb := x.marked.bank_work x.base.walk b
  have h' : ((x.sources.map (Bank.bill b)).sum:ℝ) ≤
      v.scans n * gateBound (r L) n m p T * (Bank.price b (r L) : ℝ) := by
    exact (show _ ≤ (x.base.p.length:ℝ) * Bank.price b (r L) by exact_mod_cast hb).trans
      (mul_le_mul_of_nonneg_right x.base.length (Nat.cast_nonneg _))
  refine (add_le_add ht h').trans_eq ?_
  rw [expense,Overhead.plus_eval,Overhead.times_eval,Bank.work_eq,precision_eq]
  unfold gateBound b
  push_cast
  ring

/-- The producer can be run against any consumer. The tape on the right
specifies this run, and need not be stored by the producer. -/
theorem dispatch (hi : Instance p n m C T ε) (hL : budgetLog n m T ε ≤ L) :
    let b := operationBits r L+1
    let G := v.scans n * gateBound (r L) n m p T
    let l := volume n G
    (∀ {β : Type} (consume : β → Entry (Wires n (RecordWires m g) (Fin w)) b → β) (u : β),
      (x.marked.bankPort x.base.walk b).run (Walk.radix l (r L)) consume (Walk.fuel l (r L)) u =
        ((x.tape b).foldl consume u,0)) ∧
    (x.tapeWalk b).Account (stackPrice r r L)
      (v.scans n * gateBound (Walk.price r r L) n m p T) ∧
    (∀ s ∈ x.sources,
      Bank.Fits (precision r) r L (bits (b+1)) s.2.mass ∧
      Bank.Fits (precision r) r L (b+4) (angleScript b s.2.angle s.2.piScale) ∧
      Bank.bill b s ≤ Bank.work (precision r) r L) ∧
    ((x.tapeWalk b).load:ℝ) + ((x.sources.map (Bank.bill b)).sum:ℝ) ≤
      v.scans n * gateBound (expense r L) n m p T ∧
    Delivered S A ε G d (run (x.tape b)) ∧
    ∀ q, Execution.Pointwise (unitError b) (run (x.tape b)) q → Delivered S A ε G d q :=
  ⟨fun {_} => x.marked.bank_output x.base.walk _,x.tape_account _ (account x hi hL),
    fun _ hs => Bank.equipment (x.packet_bounds _ hs) (precision r),
    charged x hi hL,sound x hi hL⟩

end CoulombDynamics.FinalTime.Maker.Circuit
