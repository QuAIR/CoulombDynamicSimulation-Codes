module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.SignalBound
public import CoulombDynamics.Workspace.Borrow.Finish
public import CoulombDynamics.Workspace.Borrow.Outer
public import CoulombDynamics.Partition.Samples

/-!
# Outer three-call recovery on the actual paired-record sector

The joint signed interpolation uses one forward, one reverse, and one
forward selection. The error refers to the complete original-record
encoding including all work bits, and is homogeneous on that sector.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix
open CoulombDynamics.Partition
open CoulombDynamics.Partition.ColorWord
open CoulombDynamics.Model (Config Op)
open CoulombDynamics.Frame (Label GeneratorTable runTerms)
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1000000

variable {n k m g K Q B q : ℕ} {A S σ V : Type}
  [Fintype S] [Address S] [DecidableEq S] [Fintype A] [DecidableEq A]

abbrev SeedProgram (n m g : ℕ) (A S : Type) (K : ℕ) :=
  Program (Wires n (RecordWires m g) (SignalPlan.Signal S K ⊕ A))

def amplify (hB : 2 ≤ B) (hK : 0 < K) (u : SeedProgram n m g A S K) :
    Program (Wires n (RecordWires m g) (FinishPool A S K)) :=
  Program.onWires (finishAt n _ A S K)
    (SignalPlan.outerCircuit hB hK (bundle n m g A S K u)).gates

omit [Fintype A] in
theorem amplify_length (hB : 2 ≤ B) (hK : 0 < K) (u : SeedProgram n m g A S K) :
    (amplify hB hK u).length ≤
      3*u.length + 26*Fintype.card S + 101*K + 161 := by
  rw [amplify,Program.length_onWires]
  refine (SignalPlan.outer_gates _ _ _).trans_eq ?_
  rw [bundle_length]

def outerLoss (B Q : ℕ) (η : ℝ) : ℝ :=
  3*η + nodeAllowance Q (outerColors B Q) *
    Real.sqrt (3 + nodeAllowance Q (outerColors B Q))

namespace Packing

variable [NeZero B] [Fintype σ] [Fintype V] [DecidableEq V]
  (P : Packing (Label n σ) V) {p : Fin k × Bool ↪ Fin n}
  {F : GeneratorTable n m g σ} {a d T η : ℝ}

theorem amplify_clean (D : Seed.BinaryField) {z : V → D.carrier} (hz : Function.Injective z)
    (hp : P.Together p) (h : Packable q T F) (ha : 0 ≤ a) (hd : a+d ≤ T) (hd' : 0 ≤ d)
    (hQ : 4 ≤ Q) (hB : 64 ≤ B) (hq : Q ≤ B)
    (ht : 32*d ≤ outerStep B Q) (hR : 64 * Q * outerColors B Q ≤ Fintype.card V)
    (hw : Seed.requirement (4 * Fintype.card V) (outerColors B Q) Q ≤ 2^D.digits)
    (u : SeedProgram n m g A (D.Coords Q (q+1)) (innerCount Q))
    (hu : Clean (seeded A (recordCode m g) (tagCode (D.Coords Q (q+1)) (innerCount Q))
        (fun _ => Equiv.refl (Fin n))) (SeedPaired p) u
      (blockDiagonal (taggedChoice (D.samples Q (q+1) B 64 (innerCount Q)
        z (Fintype.card V) (32*d) (P.table (offset F a))))) η) (hη : 0 ≤ η) :
    Clean (legal n m g (FinishPool A (D.Coords Q (q+1)) (innerCount Q))) (Paired p)
      (amplify (B:=B) (by omega) (by have := innerCount_bounds hQ; omega) u)
      (runTerms F (a+d) * (runTerms F a)ᴴ) (outerLoss B Q η) := by
  have hs := P.table_smooth (h.shift ha hd).dense
  have he := P.outer_error D.index hz h ha hd hd' hQ hB hq ht hR hw
  rw [← P.interval h ha hd] at he ⊢
  have hF := bundle_mask p hu hη
  apply finish_clean
  refine D.outer_node_error _ _ z _ _ hs _ _ (pairedProjector_self p m g)
    (norm_pairedProjector_le p m g) ?_ _ hF he
  exact fun j b => (pairedProjector_commute p
    (P.branch_respects (b:=colorNode B 64 j.val) D.index z hp h ha hd
      (D.coefficients (2 * Q * (q+1)) b))).eq

end Packing
end CoulombDynamics.Workspace.Borrow
