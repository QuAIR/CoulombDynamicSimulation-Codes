module

public import CoulombDynamics.Leaf.Expression

/-!
# Compiling bounded integer expressions

Leaves can read from any network on a common classical input. The
construction gives a concrete network with a linear dependence on the
number of arithmetic nodes, including all intermediate memory.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace
open CoulombDynamics.Workspace.Network

namespace Expr

variable {I D : Type} [Fintype D] [DecidableEq D] {w k t : ℕ}
  (v : I → Network D (Arithmetic.Z w))

def build : Expr I → Network D (Arithmetic.Z w)
  | .var i => v i
  | .lit z => constant _ (signedDigits w z)
  | .neg x => (build x).thenNet (signedNeg w)
  | .root x => (build x).thenNet (Arithmetic.root w)
  | .add x y => ((build x).fork (build y)).thenNet (signedAdd w)
  | .mul x y => ((build x).fork (build y)).thenNet (signedMul w)
  | .quot x y => ((build x).fork (build y)).thenNet (Arithmetic.quotient w)
  | .branch x y u z => (((build x).fork (build y)).fork ((build u).fork (build z))).thenNet
      (Arithmetic.branch w)

theorem build_eval (r : I → ℤ) (s : Bits D)
    (hv : ∀ i, signedValue ((v i).run s) = r i) (h : Small k r)
    (e : Expr I) (hw : (k+1)*e.weight < w) :
    signedValue ((e.build v).run s) = eval r e := by
  induction e with
  | var i => exact hv i
  | lit z =>
    rw [build,run_constant]
    exact signedValue_signedDigits (fits h (.lit z) hw)
  | neg x ih =>
    rw [weight, Nat.mul_add] at hw
    rw [build,run_thenNet,signedValue_neg,ih (by omega),eval]
  | root x ih =>
    rw [weight, Nat.mul_add] at hw
    rw [build,run_thenNet,Arithmetic.root_eval,ih (by omega),eval]
  | add x y ihx ihy =>
    have hf := fits h (.add x y) hw
    simp only [weight, Nat.mul_add] at hw
    rw [build,run_thenNet,run_fork,signedValue_add]
    · rw [ihx (by omega),ihy (by omega),eval]
    · rw [ihx (by omega),ihy (by omega)]
      exact hf
  | mul x y ihx ihy =>
    have hf := fits h (.mul x y) hw
    simp only [weight, Nat.mul_add] at hw
    rw [build,run_thenNet,run_fork,signedValue_mul]
    · rw [ihx (by omega),ihy (by omega),eval]
    · rw [ihx (by omega),ihy (by omega)]
      exact hf
  | quot x y ihx ihy =>
    simp only [weight, Nat.mul_add] at hw
    rw [build,run_thenNet,run_fork,Arithmetic.quotient_eval,ihx (by omega),ihy (by omega),eval]
  | branch x y u z ihx ihy ihu ihz =>
    simp only [weight, Nat.mul_add] at hw
    rw [build,run_thenNet,run_fork,run_fork,run_fork,Arithmetic.branch_eval,
      ihx (by omega),ihy (by omega),eval]
    split
    · exact ihu (by omega)
    · exact ihz (by omega)

def nodeCost (w t : ℕ) := t + Arithmetic.cost w + 4*(w+1)

theorem build_size (ht : ∀ i, (v i).size ≤ t) (e : Expr I) :
    (e.build v).size ≤ e.weight * nodeCost w t := by
  induction e with
  | var i =>
    rw [build,weight,one_mul]
    unfold nodeCost
    have := ht i
    omega
  | lit z =>
    rw [build,size_constant, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    apply le_trans _ (Nat.le_mul_of_pos_left (nodeCost w t) (weight_pos _))
    unfold nodeCost
    omega
  | neg x ih =>
    simp only [build,size_thenNet, size_signedNeg, Arithmetic.Z, Signed, Fintype.card_sum,
      Fintype.card_unit, Fintype.card_fin,weight,Nat.add_mul,one_mul]
    unfold nodeCost Arithmetic.cost at *
    omega
  | root x ih =>
    simp only [build,size_thenNet, Arithmetic.Z, Signed, Fintype.card_sum,
      Fintype.card_unit, Fintype.card_fin,weight,Nat.add_mul,one_mul]
    have h := Arithmetic.root_size w
    unfold nodeCost at *
    omega
  | add x y ihx ihy =>
    simp only [build,size_thenNet,size_fork, Arithmetic.Z, Signed, Fintype.card_sum,
      Fintype.card_unit, Fintype.card_fin,weight,Nat.add_mul,one_mul]
    have h := size_signedAdd w
    unfold nodeCost Arithmetic.cost at *
    omega
  | mul x y ihx ihy =>
    simp only [build,size_thenNet,size_fork, Arithmetic.Z, Signed, Fintype.card_sum,
      Fintype.card_unit, Fintype.card_fin,weight,Nat.add_mul,one_mul]
    have h := size_signedMul w
    unfold nodeCost Arithmetic.cost at *
    omega
  | quot x y ihx ihy =>
    simp only [build,size_thenNet,size_fork, Arithmetic.Z, Signed, Fintype.card_sum,
      Fintype.card_unit, Fintype.card_fin,weight,Nat.add_mul,one_mul]
    have h := Arithmetic.quotient_size w
    unfold nodeCost at *
    omega
  | branch x y u z ihx ihy ihu ihz =>
    simp only [build,size_thenNet,size_fork, Arithmetic.Z, Signed, Fintype.card_sum,
      Fintype.card_unit, Fintype.card_fin,weight,Nat.add_mul,one_mul]
    have h := Arithmetic.branch_size w
    unfold nodeCost at *
    omega

end Expr
end CoulombDynamics.Leaf
