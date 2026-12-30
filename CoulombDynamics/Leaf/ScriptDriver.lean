module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Inspect

/-!
# The candidate circuit of an integer script

One bounded network prepares the candidate address, nonzero test,
ticket comparison, and phase code. Each of these values is proved
against the same safe execution of the script.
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

structure RawScheme.Displays {D : Type} [Fintype D] [Address D] [DecidableEq D] {w : ℕ}
    (A : RawScheme D w) (s j : ℕ) (x y : Bits D) (p : Polar) : Prop where
  move : p.scale ≠ 0 → A.move.run x = y
  enabled : A.enabled.run x () = 1 ↔ p.scale ≠ 0
  allow : A.allow.run x () = 1 ↔ j < p.count s
  angle : signedValue (A.angle.run x) = p.phaseCode s

namespace Script

variable {I J : Type} {σ : I → ℤ} {r t : J → ℤ} {p : Polar}
    {k n b : ℕ} {c : Script I J}

variable {D : Type} [Fintype D] [Address D] [DecidableEq D] {w a s u j : ℕ}
  [Fintype I] [Address I] [Fintype J] [Address J] [DecidableEq I] [DecidableEq J]
  (v : I ⊕ J → Network D (Arithmetic.Z w))
  (y : Expr (I ⊕ J)) (f : D → Condition (I ⊕ J))

def width (k n b s u : ℕ) :=
  wordLimit k b + ((k+1)*(b+1)+1)*(bill n s u+4) + 1

theorem width_pos (k n b s u : ℕ) : 0 < width k n b s u := Nat.succ_pos _

def driver (c : Script I J) (s : ℕ) (hw : 0 < w) : RawScheme D w where
  move := assemble fun i => test v c hw (resultBit c.length (f i))
  enabled := test v c hw (active I J c.length)
  allow := test v c hw (acceptTicket c.length s y)
  angle := output v c ((total I J c.length).code s)

theorem driver_eval (hc : Fits c n b) (hw : width k n b s u ≤ w)
    (hy : y.weight ≤ u) (hf : ∀ i, (f i).term.weight ≤ u)
    (x out : Bits D) (hv : ∀ i, signedValue ((v i).run x) = Sum.elim σ r i)
    (hσ : Small k σ) (h : Run k σ c r t p) (hj : eval (Sum.elim σ t) y = j)
    (hout : p.scale ≠ 0 → ∀ i, (f i).holds (Sum.elim σ t) ↔ out i = 1) :
    (driver v y f c s ((width_pos _ _ _ _ _).trans_le hw)).Displays s j x out p := by
  have h₁ : wordLimit k b < w := by unfold width at hw; omega
  have h₂ : ((k+1)*(b+1)+1)*(bill n s u+4) < w := by unfold width at hw; omega
  have test' (d : Condition (Regs I J c.length)) (hd : d.term.weight ≤ bill n s u) :
      (test v c ((Nat.zero_le _).trans_lt h₁) d).run x () = 1 ↔
        d.holds (state σ c r c.length) :=
    test_eval v hc h₁ x hv hσ h d
      ((Nat.mul_le_mul_left _ (Nat.add_le_add_right hd _)).trans_lt h₂)
  constructor
  · intro hp
    funext i
    rw [driver,assemble_run]
    have he := (test' _ (bit_cost (hf i) c.length n s)).trans
      ((h.bit_eval _).trans (hout hp i))
    exact (show ∀ x y : Bit, (x = 1 ↔ y = 1) → x = y by decide) _ _ he
  · exact (test' _ (active_cost _ _ hc.length)).trans h.active_eval
  · exact (test' _ (ticket_cost hc.length hy)).trans (h.ticket_eval hj)
  · have he := code_cost (s:=s) (u:=u) I J hc.length
    rw [driver,output_eval v hc h₁ x hv hσ h _
      ((Nat.mul_le_mul_left _ (he.trans (Nat.le_add_right _ 4))).trans_lt h₂),
      PolarExpr.code_eval,h.total_read]

end Script
end CoulombDynamics.Leaf
