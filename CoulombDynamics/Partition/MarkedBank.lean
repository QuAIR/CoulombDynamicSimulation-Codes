module

public import CoulombDynamics.Partition.NodeVisit
public import CoulombDynamics.Partition.LeafVisit
public import CoulombDynamics.Uniform.Stream.TaggedPass
public import CoulombDynamics.Uniform.Coefficients.Labelled

/-!
# Labelled short code at each selected bank position

The only stored program for a pass is the block for the current row.
A sign column uses ordinary labelled phase gates.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition

open Execution Workspace CoulombDynamics.Uniform
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {D X : Type} {n a z : ℕ}

namespace Bank

def markPass (p : Fin n → Program D) (h : ∀ i, (p i).length ≤ a)
    (l : ∀ i, Program.Labelled z (p i)) :
    Marked z (passes p h).code := by
  unfold passes
  exact Marked.indexed (f:=fun i => .leaf (p i)) (fun i => Marked.leaf (l i))

def markTogether (p : Fin n → Program D) (h : ∀ i, (p i).length ≤ a)
    (l : ∀ i, Program.Labelled z (p i)) :
    Marked z (togetherWalk p h).code :=
  markPass (programs p) (fun i => (Program.length_onWires _ _).le.trans (h i))
    (fun i => (l i).onWires (port i))

def markAcross (X : Type) (n : ℕ) (p : Program D) (h : p.length ≤ a)
    (l : Program.Labelled z p) : Marked z (acrossWalk X n p h).code :=
  (markTogether (fun _ : Fin n => p) (fun _ => h) (fun _ => l)).onWires Function.Embedding.inr

end Bank

namespace Window

open ColorWord ControlWord Dispatch.Costs

variable {N Q S R P w H m g : ℕ}

def markLayer (a : Room N Q P w H) (S m g : ℕ) (hS : 0 < S)
    (c : Code (SignalPlan.Bank Empty (SeedWires N Q P) (innerCount Q)))
    (hc : c.length ≤ 12*(Fintype.card (SeedWires N Q P)+innerCount Q)+41)
    (l : Code.Labelled z c) :
    Marked (z+1) (layerVisit a S m g hS c hc).code := by
  have hl : (switch c).length ≤ cellPrice H :=
    (switch_length c).trans ((show 5*c.length ≤ cellCost N Q P by unfold cellCost; omega).trans
      a.cell_price)
  exact Bank.markAcross (Array S w m g) S (switch c) hl (l.control 1).compile

def markWake (a : Room N Q P w H) (S m g : ℕ) (hS : 0 < S) (b : Bool) :
    Marked (SignalPlan.innerWidth Q + 1) (wakeVisit a S m g hS b).code :=
  markLayer a S m g hS _ (by rw [SignalPlan.start_length]; omega)
    (SignalPlan.inner_start_labelled a.four Empty (SeedWires N Q P) b)

def markPulse (a : Room N Q P w H) (S m g : ℕ) (hS : 0 < S) (b c : Bool) :
    Marked (SignalPlan.innerWidth Q + 1) (pulseVisit a S m g hS b c).code :=
  markLayer a S m g hS _ ((SignalPlan.inner a.four).reflect_length _ _ b c)
    (SignalPlan.inner_reflect_labelled a.four Empty (SeedWires N Q P) b c)

def markPhase (a : Room N Q P w H) (S R m g : ℕ) [NeZero S] :
    Marked 1 (Dispatch.phaseVisit a S R m g).code := by
  have hl : (Code.compile (Wall.phase (innerCount Q+1))).length ≤ tags H+1 := by
    rw [Code.length_compile,Wall.phase_length]
    exact Nat.succ_le_succ a.label
  exact (Bank.markTogether (fun _ : Fin S => Code.compile (Wall.phase (innerCount Q+1)))
    (fun _ => hl) (fun _ => (Wall.phase_one _).compile)).onWires Dispatch.phasePort

end Window
end CoulombDynamics.Partition
