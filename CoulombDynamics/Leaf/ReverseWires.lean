module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.ReturnCatalog
public import CoulombDynamics.Leaf.Registers

/-!
# Reverse the address with fixed wire complements

All bits outside the two direction fields are copied identically. The
forward network can therefore serve both halves of the round-trip test.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace

namespace Mask

variable {I : Type}

def act (r : I → Bool) (x : Bits I) : Bits I :=
  fun i => if r i then flipBit (x i) else x i

theorem twice (r : I → Bool) : Function.Involutive (act r) := by
  intro x
  funext i
  by_cases h : r i <;> simp [act,h]

variable [Fintype I] [Execution.Address I] [DecidableEq I]

def network (r : I → Bool) : Network I I :=
  Expr.assemble fun i => if r i then (Network.bit i).negate else Network.bit i

@[simp] theorem run (r : I → Bool) (x : Bits I) : (network r).run x = act r x := by
  funext i
  have he (b : Bit) : b + 1 = flipBit b := by fin_cases b <;> rfl
  by_cases h : r i <;> simp [network,act,h,he]

theorem size (r : I → Bool) :
    (network r).size ≤ Fintype.card I * (6 + Fintype.card I + 3) := by
  unfold network
  apply Expr.assemble_size
  intro i
  split <;> simp

end Mask

namespace Tape

variable {m J q : ℕ}

def highMask : High m J q → Bool
  | .inr (_, .inr (.inr (.inl _))) => true
  | .inr (_, .inr (.inr (.inr (.inr (.inl _))))) => true
  | _ => false

theorem read_highMask (x : Bits (High m J q)) :
    high m J q (Mask.act highMask x) = togglePaths (high m J q x) := by
  rfl

end Tape

namespace Rates

set_option synthInstance.maxSize 2048

variable (z : FinalTime.Stage) (m J q s w : ℕ)

def mask : Fields z m J q → Bool :=
  match z with
  | .bare => fun _ => false
  | .rotation | .central => Tape.highMask

def addressMask : Address z m J q s w → Bool
  | .inr (.inr (.inr i)) => mask z m J q i
  | _ => false

def fullMask (D : Type) : D ⊕ Address z m J q s w → Bool :=
  Sum.elim (fun _ => false) (addressMask z m J q s w)

theorem parse_mask (x : Bits (Address z m J q s w)) :
    parse z m J q s w (Mask.act (addressMask z m J q s w) x) =
      Prod.map id (toggleGroup (toggle z m J q)) (parse z m J q s w x) := by
  cases z <;> rfl

theorem toggle_twice : Function.Involutive (toggle z m J q) := by
  cases z
  · exact fun _ => rfl
  all_goals
    change Function.Involutive (togglePaths (m:=m) (J:=J) (q:=q))
    rintro ⟨i,u⟩
    simp [togglePaths,Prod.map]

theorem group_twice : Function.Involutive (toggleGroup (w:=w) (q:=q) (toggle z m J q)) := by
  rintro ⟨i,u,v⟩
  exact congrArg (fun a => (i,u,a)) (toggle_twice z m J q v)

theorem pack_mask {ι : Type*} {D : Type} (e : ι ↪ Bits D)
    (x : ι) (j : Fin (2^s)) (a : GroupPaths w q (Inner z m J q)) :
    Mask.act (fullMask z m J q s w D) (packBits e (parse z m J q s w) (x,j,a)) =
      packBits e (parse z m J q s w) (x,j,toggleGroup (toggle z m J q) a) := by
  obtain ⟨u,hu⟩ := (parse z m J q s w).surjective (j,a)
  have he := parse_mask z m J q s w u
  rw [hu] at he
  rw [← hu,packBits_read,show (j,toggleGroup (toggle z m J q) a) = _ from he.symm,packBits_read]
  funext i
  cases i <;> rfl

end Rates
end CoulombDynamics.Leaf
