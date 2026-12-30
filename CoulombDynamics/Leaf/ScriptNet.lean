module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Total

/-!
# Network compilation for a bounded script

Every step uses the same register bank. The word-width condition
depends only on the input exponent and the largest single update.
The readout builds further integer expressions over the final bank.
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
open CoulombDynamics.Workspace.Network CoulombDynamics.Leaf.Expr
namespace Script

variable {I J : Type} {σ : I → ℤ} {r t : J → ℤ} {p : Polar}
    {k n b : ℕ} {c : Script I J}

variable {D : Type} [Fintype D] [DecidableEq D] {w a : ℕ}
  (v : I ⊕ J → Network D (Arithmetic.Z w))

def start (n : ℕ) : Regs I J n → Network D (Arithmetic.Z w) :=
  Sum.elim v (fun _ => constant D (signedDigits w 0))

variable [Fintype I] [Address I] [Fintype J] [Address J] [DecidableEq I] [DecidableEq J]

def network (c : Script I J) : Network D (Bank (Regs I J c.length) w) :=
  program (start v c.length) (moves c)

def wordLimit (k b : ℕ) := ((k+1)*(b+1)+1)*(2*b+1)

theorem network_run (hc : Fits c n b) (hw : wordLimit k b < w) (x : Bits D)
    (hv : ∀ i, signedValue ((v i).run x) = Sum.elim σ r i)
    (hσ : Small k σ) (h : Run k σ c r t p) :
    read ((network v c).run x) = state σ c r c.length := by
  apply program_run (k:=(k+1)*(b+1)) _ _ x (fun i y => y = state σ c r i)
  · rw [initial]
    funext i
    cases i with
    | inl i => exact hv i
    | inr j => exact signedValue_signedDigits (z:=0) (by simp)
  · exact fun i j => (Nat.mul_le_mul_left _ (move_weight hc i j)).trans_lt hw
  · rintro i y rfl
    exact ⟨state_small hσ h hc _,transfer_moves i⟩

@[simp] theorem card_regs (I J : Type) [Fintype I] [Address I] [Fintype J] [Address J] (n : ℕ) :
    Fintype.card (Regs I J n) = Fintype.card I + Fintype.card J + n*6 := by
  simp [Regs,FactorCell]

def cost (j w a n b : ℕ) := programCost (j+n*6) w (a+(1+w)) n (2*b+1)

theorem network_size (hc : Fits c n b) (hv : ∀ i, (v i).size ≤ a) :
    (network v c).size ≤ cost (Fintype.card I + Fintype.card J) w a n b := by
  have hs : ∀ i, (start v c.length i).size ≤ a+(1+w) := by
    rintro (i|j)
    · exact (hv i).trans (Nat.le_add_right _ _)
    · simp [start,Arithmetic.Z,Signed]
  apply (program_size _ _ hs (move_weight hc)).trans
  rw [card_regs]
  have h := hc.length
  unfold cost programCost machineCost batchCost
  dsimp only
  gcongr

def output (c : Script I J) (e : Expr (Regs I J c.length)) :=
  (network v c).thenNet (build (selectField w) e)

theorem output_eval (hc : Fits c n b) (hw : wordLimit k b < w) (x : Bits D)
    (hv : ∀ i, signedValue ((v i).run x) = Sum.elim σ r i)
    (hσ : Small k σ) (h : Run k σ c r t p)
    (e : Expr (Regs I J c.length)) (he : ((k+1)*(b+1)+1)*e.weight < w) :
    signedValue ((output v c e).run x) = eval (state σ c r c.length) e := by
  rw [output,run_thenNet]
  apply build_eval _ _ _ _ (state_small hσ h hc _) _ he
  exact fun i => congrFun (network_run v hc hw x hv hσ h) i

def outCost (j w a n b u : ℕ) :=
  cost j w a n b + u*nodeCost w (1+w) + (j+n*6)*(1+w)

theorem output_size (hc : Fits c n b) (hv : ∀ i, (v i).size ≤ a)
    {e : Expr (Regs I J c.length)} {u : ℕ} (he : e.weight ≤ u) :
    (output v c e).size ≤ outCost (Fintype.card I + Fintype.card J) w a n b u := by
  rw [output,size_thenNet,card_bank,card_regs]
  have hs : ∀ i : Regs I J c.length, (selectField w i).size ≤ 1+w := by
    intro i
    simp [selectField,Arithmetic.Z,Signed]
  exact Nat.add_le_add (Nat.add_le_add (network_size _ hc hv)
    ((build_size _ hs e).trans (Nat.mul_le_mul_right _ he)))
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc.length) _))

end Script
end CoulombDynamics.Leaf
