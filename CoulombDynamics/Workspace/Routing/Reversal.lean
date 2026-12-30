module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.Endpoints

/-!
# A reversible variable-interval reversal on a single array
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

open Execution Borrow Fin.NatCast

variable {X I : Type} [Fintype X] [DecidableEq X] {n m w : ℕ}
  [NeZero n] [Fintype I] [Address I]

def reversalCost (m w d : ℕ) :=
  2*(w*(4*endBudget m w+2+30*d)) + 2*(4*endBudget m w+2+15*d)

namespace Endpoints

variable (e : Endpoints X m w)

def flipStrip (n : ℕ) (I : Type) [Fintype I] [Address I] (odd : Bool) :
    Code (ControlledWires (Fin n × I) X (endBudget m w)) :=
  selectedPlane I (turn odd) (e.test odd)

def reversal (n : ℕ) [NeZero n] (I : Type) [Fintype I] [Address I] :
    Code (ControlledWires (Fin n × I) X (endBudget m w)) :=
  slide e.center n I ++ e.flipStrip n I false ++ e.flipStrip n I true ++
    Code.inverse (slide e.center n I)

theorem reversal_length (n : ℕ) [NeZero n] (I : Type) [Fintype I] [Address I] :
    (e.reversal n I).length ≤ n * reversalCost m w (Fintype.card I) := by
  let d := Fintype.card I
  let t := 4*endBudget m w + 2
  have ht : t ≤ n*t := Nat.le_mul_of_pos_left _ (NeZero.pos n)
  have hs : (slide e.center n I).length ≤ n*(w*(t+30*d)) :=
    (slide_length e.center n I).trans ((Nat.mul_le_mul_left w
      (Nat.add_le_add ht (le_refl (30*n*d)))).trans_eq (by ring))
  have hp (b : Bool) : (e.flipStrip n I b).length ≤ n*(t+15*d) :=
    selectedPlane_length I (turn b) (e.test b)
  simp only [reversal,List.length_append,Code.length_inverse]
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hs (hp false)) (hp true)) hs).trans_eq
    (by unfold reversalCost t d; ring)

variable [DecidableEq I]

omit [NeZero n] in
theorem flipStrip_moves (odd : Bool) (z : Bits X) (h : e.lo z ≤ e.hi z) (hn : n < 2^w)
    (x : Fin n → Bits I) :
    Moves (e.flipStrip n I odd) (triple (Function.uncurry x) z 0)
      (triple (Function.uncurry (x ∘ mask (turn odd) (Inside odd (e.hi z-e.lo z)))) z 0) :=
  selectedPlane_moves (turn_twice odd) (inside_turn _ _) (e.test odd) z
    (fun i hi => e.test_iff odd i hi z h hn) x

theorem reversal_moves (z : Bits X) (h : e.lo z ≤ e.hi z) (hb : e.hi z ≤ n)
    (hn : n < 2^w) (x : Fin n → Bits I) :
    Moves (e.reversal n I) (triple (Function.uncurry x) z 0)
      (triple (Function.uncurry (x ∘ mirror (e.lo z) (e.hi z))) z 0) := by
  let c := (value (shiftWord e.center z) : Fin n)
  have hs : (fun i => (x ∘ mirror (e.lo z) (e.hi z)) (i+c)) =
      (fun i => x (i+c)) ∘ reflect (e.hi z-e.lo z) := by
    funext i
    simp only [c,Function.comp_apply,e.center_value z h (hb.trans_lt hn)]
    exact congrArg x (mirror_reflect h hb i)
  have hr := slide_moves e.center z (x ∘ mirror (e.lo z) (e.hi z))
  rw [hs] at hr
  exact ((((slide_moves e.center z x).append (e.flipStrip_moves false z h hn _)).append
    (e.flipStrip_moves true z h hn _))).append hr.inverse

end Endpoints

end CoulombDynamics.Workspace.Routing
