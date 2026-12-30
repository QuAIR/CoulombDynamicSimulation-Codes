module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.PrintRecovered
public import CoulombDynamics.Leaf.ControlCost

/-!
# Finite parameter descriptions for a guarded window

The final enable adds just one control to the recovered segment.
The width of the signed phase word is already charged inside the
checked budget.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace
open Function.Embedding
set_option synthInstance.maxSize 2048

namespace Guard

variable {D A : Type} [Fintype A] [Address A] {k w : ℕ} {p : Code (D ⊕ A)}

theorem dispatch_printable (i : D) (hp : Code.Printable w p) (hk : Fintype.card A + 1 ≤ k) :
    Code.Printable (w+1) (dispatch i p hk) := by
  have hc : Code.Printable (w+1) (copy (W:=D ⊕ A) (.inl i)) :=
    .cons (Pulse.Printable.flip _) .nil
  exact ((hc.append (hp.control 1)).append hc.inverse).onWires _

end Guard

namespace WindowSpec

variable {n m g q b w d s R Q H a k : ℕ} {z : FinalTime.Stage}

theorem printable (A : RawScheme (Branch.WindowData.Port z n m g q w d s R) a)
    (hw : Query.width (Fintype.card (workspace A)) d Q ≤ k) :
    Code.Printable (s+a+1+1) (recovered A Q hw) :=
  Query.circuit_printable
    (Query.addressed_printable (A.protect.printable s (direction z n m g q w d s R))
      (Nat.succ_pos _)) (Nat.succ_pos _) Q hw

open BoundedBy Precision

def Load.allowance (x : Load) :=
  usage x.a (clock x.Q x.H) x.Q x.l +
    charge x.z x.n x.m x.g x.q x.w x.R x.b x.Q x.H + x.Q + x.q + 128

def Load.allowance_bound : BoundedBy Load.H Load.allowance :=
  (((Load.usage_bound.add Load.charge_bound).add ((input Load.H).mono Load.accuracy)).add
    ((input Load.H).mono Load.order)).add (const 128)

theorem billed {P : Overhead} (hP : ∀ x : Load, x.allowance ≤ P x.H)
    (hn : n ≤ 2^H) (hm : m ≤ 2^H) (hg : g ≤ 2^H)
    (hq : q ≤ H) (hw : w ≤ H) (hR : R ≤ H) (hb : b ≤ H) (hQ : Q ≤ H)
    (A : RawScheme (Branch.WindowData.Port z n m g q w (clock Q H) (ticket Q q) R) a)
    (hA : (checked A).budget ≤ charge z n m g q w R b Q H) :
    usage (Fintype.card (workspace A)) (clock Q H) Q
      (Query.addressed (checked A).circuit).length ≤ P H ∧
      ticket Q q + a + 1 + 1 + 1 ≤ P H := by
  have haux : Fintype.card (workspace A) ≤
      charge z n m g q w R b Q H + labels z n m q w Q := by
    unfold workspace
    rw [Fintype.card_sum]
    exact Nat.add_le_add_right ((checked A).width.trans hA) _
  have hlen : (Query.addressed (checked A).circuit).length ≤
      2*charge z n m g q w R b Q H + 2*labels z n m q w Q := by
    rw [Query.length_addressed]
    exact Nat.add_le_add_right ((checked A).length.trans (Nat.mul_le_mul_left 2 hA)) _
  have hu := hP ⟨z,n,m,g,q,w,R,b,Q,H,_,_,hn,hm,hg,hq,hw,hR,hb,hQ,haux,hlen⟩
  have ha : a ≤ (checked A).budget := by
    rw [Checked.budget]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  dsimp only [Load.allowance] at hu
  constructor
  · exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hu)))
  · change ticket Q q + a + 1 + 1 + 1 ≤ Overhead.eval H P
    unfold ticket
    omega

end WindowSpec
end CoulombDynamics.Leaf
