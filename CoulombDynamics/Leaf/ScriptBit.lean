module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.ScriptNet

/-!
# Testing a register condition with one output bit

The selected bit is the low magnitude bit of a certified zero
or one. This test is independent of the convention for signed zero.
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

variable [Fintype I] [Address I] [Fintype J] [Address J] [DecidableEq I] [DecidableEq J]

def test (c : Script I J) (hw : 0 < w) (d : Condition (Regs I J c.length)) :
    Network D Unit :=
  (output v c (d.int 1 0)).thenNet (bit (.inr ⟨0,hw⟩))

theorem test_weight {K : Type} (d : Condition K) :
    (d.int 1 0).weight = d.term.weight+4 := rfl

theorem test_eval (hc : Fits c n b) (hw : wordLimit k b < w) (x : Bits D)
    (hv : ∀ i, signedValue ((v i).run x) = Sum.elim σ r i)
    (hσ : Small k σ) (h : Run k σ c r t p)
    (d : Condition (Regs I J c.length))
    (he : ((k+1)*(b+1)+1)*(d.term.weight+4) < w) :
    (test v c ((Nat.zero_le _).trans_lt hw) d).run x () = 1 ↔
      d.holds (state σ c r c.length) := by
  have hh := output_eval v hc hw x hv hσ h (d.int 1 0) he
  let y := (output v c (d.int 1 0)).run x
  let i : Fin w := ⟨0,(Nat.zero_le _).trans_lt hw⟩
  change signedValue y = _ at hh
  rw [Condition.eval_int,eval_one,eval_zero] at hh
  have ht := digit_value (magnitude y) i
  rw [← natAbs_signedValue,hh] at ht
  change magnitude y i = 1 ↔ _
  rw [Fin.ext_iff,ht]
  dsimp only [i]
  split <;> simp_all

theorem test_size (hc : Fits c n b) (hv : ∀ i, (v i).size ≤ a)
    (hw : 0 < w) {d : Condition (Regs I J c.length)} {u : ℕ} (he : d.term.weight ≤ u) :
    (test v c hw d).size ≤
      outCost (Fintype.card I + Fintype.card J) w a n b (u+4) + 1 + (1+w) := by
  rw [test,size_thenNet,size_bit]
  have hs := output_size v hc hv (e:=d.int 1 0) (u:=u+4) (by rw [test_weight]; omega)
  simpa [Arithmetic.Z,Signed] using hs

end Script
end CoulombDynamics.Leaf
