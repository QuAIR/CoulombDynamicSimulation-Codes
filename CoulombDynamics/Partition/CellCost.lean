module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.CellOperations
public import CoulombDynamics.Partition.RecoveryList

/-!
# Size, schedule and idle behavior of the head operations
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Execution Matrix ControlWord ColorWord
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 620000

namespace Bank

variable {W D I : Type} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
  [Fintype I] [Address I] [DecidableEq I]

theorem ket_one (p : Program W) (x : Bits W) (h : Program.eval p x x = 1) :
    Sends p x x := by
  let e : Unit ↪ Bits W := ⟨fun _ => x,fun _ _ _ => Subsingleton.elim ..⟩
  have he : Program.eval p * encode e = encode e * (1 : Matrix Unit Unit ℂ) :=
    exact_gate _ _ _ _ (by simp) (by rintro ⟨⟩ ⟨⟩; exact h.trans (Matrix.one_apply_eq _).symm)
  rw [Matrix.mul_one] at he
  change Program.eval p *ᵥ ket (e ()) = ket (e ())
  rw [← encode_ket,Matrix.mulVec_mulVec,he]

theorem across_idle (D I : Type) [Fintype D] [DecidableEq D] [Fintype I] [Address I] [DecidableEq I]
    (p : Program W) (hp : Program.eval p 0 0 = 1) : Sends (across D I p) 0 0 := by
  apply ket_one
  rw [across,placed_entry]
  change (1 : Operator D) 0 0 * (∏ _ : I, Program.eval p 0 0) = _
  simp [hp]

omit [Fintype W] [Fintype D] [DecidableEq W] [DecidableEq D] [DecidableEq I] in
theorem across_length (D I : Type) [Fintype I] [Address I] (p : Program W) {u : ℕ} (hp : p.length ≤ u) :
    (across D I p).length ≤ Fintype.card I * u := by
  rw [across,Program.length_onWires]
  exact together_length _ (fun _ => hp)

omit [Fintype W] [Fintype D] in
theorem across_depth (D I : Type) [DecidableEq D] [Fintype I] [Address I] [DecidableEq I]
    (p : Program W) {u : ℕ} (hp : p.length ≤ u) :
    RunsIn (across D I p) u :=
  (together_depth (fun _ : I => p) (fun _ => (RunsIn.sequential p).weaken hp)).map _

end Bank

namespace Window

variable {N Q P S w m g : ℕ} (hQ : 4 ≤ Q)

def cellCost (N Q P : ℕ) := 60 * (Fintype.card (SeedWires N Q P) + innerCount Q) + 205

theorem cell_cost (N Q P : ℕ) : Fintype.card (CellRow N Q P) ≤ cellCost N Q P := by
  change Fintype.card (SignalPlan.Bank Empty (SeedWires N Q P) (innerCount Q) ⊕ Unit) ≤ _
  rw [Fintype.card_sum,SignalPlan.bank_card,Fintype.card_unit,cellCost]
  simp only [Fintype.card_eq_zero]
  omega

theorem switch_length {W : Type} (p : Code W) :
    (switch p).length ≤ 5 * p.length := by
  rw [switch,Code.length_compile]
  exact Code.length_control _ _

theorem layer_budget (N P S w m g : ℕ) (c : Code (SignalPlan.Bank Empty
    (SeedWires N Q P) (innerCount Q))) (hc : c.length ≤
      12 * (Fintype.card (SeedWires N Q P) + innerCount Q) + 41) :
    let p : Program (Register N Q P S w m g) := Bank.across _ _ (switch c)
    Sends p 0 0 ∧ p.length ≤ S * cellCost N Q P ∧ RunsIn p (cellCost N Q P) := by
  have h : (switch c).length ≤ cellCost N Q P := (switch_length c).trans (by unfold cellCost; omega)
  exact ⟨Instances.sends (Bank.across_idle _ _ _ (switch_low c)),
    (Bank.across_length _ _ _ h).trans_eq (by rw [Fintype.card_fin]),
    Instances.runs (Bank.across_depth _ _ _ h)⟩

theorem wake_budget (N P S w m g : ℕ) (upper : Bool) :
    let p := wake N P S w m g hQ upper
    Sends p 0 0 ∧ p.length ≤ S * cellCost N Q P ∧ RunsIn p (cellCost N Q P) := by
  exact layer_budget N P S w m g ((SignalPlan.inner hQ).start Empty (SeedWires N Q P) upper)
    (by rw [SignalPlan.start_length]; omega)

theorem pulse_budget (N P S w m g : ℕ) (upper minus : Bool) :
    let p := pulse N P S w m g hQ upper minus
    Sends p 0 0 ∧ p.length ≤ S * cellCost N Q P ∧ RunsIn p (cellCost N Q P) :=
  layer_budget N P S w m g _ ((SignalPlan.inner hQ).reflect_length _ _ upper minus)

end Window
end CoulombDynamics.Partition
