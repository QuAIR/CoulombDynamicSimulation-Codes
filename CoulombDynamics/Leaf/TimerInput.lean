module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.TimerBank

/-!
# Initializing the arithmetic script

The same timer bank can prepare the immutable fields, the
initial velocities and transfer counters, and zero snapshots.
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
open CoulombDynamics.Leaf.Formula CoulombDynamics.Leaf.Expr
namespace Timer

variable {X : Type*} {D : Type} {q J a b j k w : ℕ} {x : X → Bits D}
  {P : X → Pattern (Position q) J q}

variable [Fintype D] [Address D] [DecidableEq D]

def inputCost (d q w b t : ℕ) :=
  size d q w b + t*nodeCost w (1+w) + (d+q*q)*(1+w)

def input {t : ℕ} {r : X → Register q → ℤ}
    (h : ∀ i : Fin q, Walk.Readable (state x P i.val) b P)
    (hq : q ≤ 2^k) (hw : (k+1)*updateCost q b < w)
    (hr : ∀ i, Integer (state x P q) t (fun s => r s i))
    (hw' : (k+1)*(t+1) < w) :
    { v : Pins D q ⊕ Register q → Network D (Arithmetic.Z w) //
      (∀ i, (v i).size ≤ inputCost (Fintype.card D) q w b (t+1)) ∧
      ∀ s i, signedValue ((v i).run (x s)) = Sum.elim (state x P q s) (r s) i } := by
  obtain ⟨p,hp,he⟩ := bank h hq hw
  have hu : ∀ i : Pins D q ⊕ Register q, Integer (state x P q) (t+1)
      (fun s => Sum.elim (state x P q s) (r s) i) := by
    rintro (i|i)
    · exact (Integer.read _ i).mono (by omega)
    · exact (hr i).mono (by omega)
  let e i := (hu i).val
  have hv i := (hu i).property.1
  have hv' i := (hu i).property.2
  refine ⟨fun i => p.thenNet ((e i).build (selectField w)),?_,?_⟩
  · intro i
    have hh := build_size (selectField (I:=Pins D q) w) (t:=1+w)
      (fun i => by simp [selectField,Arithmetic.Z,Signed]) (e i)
    rw [Network.size_thenNet,card_bank]
    simp only [Pins,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    exact Nat.add_le_add_right (Nat.add_le_add hp (hh.trans (Nat.mul_le_mul_right _ (hv i)))) _
  · intro s i
    rw [Network.run_thenNet]
    refine Eq.trans ?_ (hv' i s)
    have hf : ∀ j, signedValue (((selectField w) j).run (p.run (x s))) = state x P q s j :=
      fun j => congrFun (he s) j
    exact build_eval _ _ _ hf (small x P q s hq) _ ((Nat.mul_le_mul_left _ (hv i)).trans_lt hw')

end Timer
end CoulombDynamics.Leaf
