module

public import CoulombDynamics.Leaf.PlaceStep

/-!
# The rejection flag on the complete register

When the unit clock runs at mass one half the comparison is against
an integer factorial threshold. The flag test acts only on the coins
and that one bit, leaving the complete counter state unchanged.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace
open scoped Kronecker

namespace Layout

set_option synthInstance.maxSize 1024

def oneBit : Bit ≃ Bits Unit := (Equiv.funUnique Unit Bit).symm

def flip : Code Unit := [.one () notPulse]

theorem flip_entry (x y : Bit) : Code.eval flip (oneBit x) (oneBit y) = notPulse.matrix x y := by
  have h := congrFun (unary_not () (oneBit y)) (oneBit x)
  rw [mulVec_ket, ket_apply] at h
  have he : Function.update (oneBit y) () (flipBit (oneBit y ())) = oneBit (flipBit y) := by
    funext i
    cases i
    rw [Function.update_self]
    rfl
  change Program.eval [unary () notPulse] _ _ = _
  rw [h, he, notPulse_matrix]
  simp only [Equiv.apply_eq_iff_eq]
  fin_cases x <;> fin_cases y <;> rfl

def flagBlock (p b c : ℕ) (u : Query.Coin p b c) := Grid.flag (1/2) 1 (Grid.coinEquiv p b c u)

abbrev flagOp (z : Bits Unit) : Operator Unit := if z () = 1 then Code.eval flip else 1

def bitTest (p b c : ℕ) :
    Exact (Exact.controlInput (Grid.CoinWires p b c) oneBit) (blockDiagonal (flagBlock p b c)) := by
  refine Exact.switched oneBit (Sampling.reject p b c) (Network.byBit 1 flip)
    flagOp _ (Network.eval_byBit _ _) ?_
  intro v x y
  rw [flagOp, Sampling.run_reject p b c v (by norm_num : (1/2:ℝ)*1 = 1/2), flagBlock, Grid.flag]
  dsimp only
  split
  · simp [Matrix.one_apply]
  · simp [flip_entry]

def rejectCost (p c : ℕ) := 1 + (p+1)*(26*c^2 + 152*c + 30)

theorem gates_bitTest (p b c : ℕ) : (bitTest p b c).gates ≤ 2*rejectCost p c + 5 := by
  rw [bitTest, Exact.gates_switched]
  have h := (Network.cost_le _).trans (Sampling.size_reject p b c)
  have h' := Network.length_byBit 1 flip
  simp only [flip, List.length_cons, List.length_nil] at h' ⊢
  unfold rejectCost
  omega

theorem width_bitTest (p b c : ℕ) : (bitTest p b c).width ≤ 1+rejectCost p c := by
  rw [bitTest, Exact.width_switched, Fintype.card_unit]
  exact Nat.add_le_add_left ((Network.memory_le _).trans (Sampling.size_reject _ _ _)) _

variable {D S : Type} [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S]
  {p b c : ℕ}

def flagIndex (D S : Type) (p b c : ℕ) :
    Reg D S p b c ≃ (Bit × Query.Coin p b c) × Joint D S p where
  toFun x := ((x.1.2,x.2),x.1.1)
  invFun y := ((y.2,y.1.1),y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def flagWires (D S : Type) (p b c : ℕ) :
    (Grid.CoinWires p b c ⊕ Unit) ↪ All D S p b c where
  toFun
    | .inl u => .inr (.inr (.inr (.inr u)))
    | .inr a => .inr (.inr (.inr (.inl a)))
  inj' := by rintro (u|a) (u'|a') h <;> simp_all

def rejectMatrix (D S : Type) [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S]
    (p b c : ℕ) : Matrix (Reg D S p b c) (Reg D S p b c) ℂ :=
  blockDiagonal fun u => (1 : JMat D S p) ⊗ₖ flagBlock p b c u

def rejection (D S : Type) [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S]
    (p b c : ℕ) : Exact (encodeReg D S p b c) (rejectMatrix D S p b c) := by
  refine (bitTest p b c).scatter _ (flagWires _ _ _ _ _) (flagIndex _ _ _ _ _) ?_ ?_ ?_
  · intro x
    funext i
    cases i <;> rfl
  · intro x y h
    change x.1.1 = y.1.1 at h
    rw [rest_eq_iff]
    rintro (d|s|i|a|u) hn
    · exact congrFun (congrArg (fun z : Joint D S p => z.1.1) h) d
    · exact congrFun (congrArg (fun z : Joint D S p => z.1.2) h) s
    · exact congrFun (congrArg (fun z : Joint D S p => counter p z.2) h) i
    · exact False.elim (hn ⟨.inr a,rfl⟩)
    · exact False.elim (hn ⟨.inl u,rfl⟩)
  · intro x y
    simp only [rejectMatrix, flagIndex, Equiv.coe_fn_mk, Matrix.blockDiagonal_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    split_ifs <;> rfl

theorem gates_rejection (p b c : ℕ) :
    (rejection D S p b c).gates ≤ 2*rejectCost p c + 5 := by
  rw [rejection, Exact.gates_scatter]
  exact gates_bitTest _ _ _

theorem width_rejection (p b c : ℕ) :
    (rejection D S p b c).width ≤ 1+rejectCost p c := width_bitTest p b c

end Layout
end CoulombDynamics.Leaf
