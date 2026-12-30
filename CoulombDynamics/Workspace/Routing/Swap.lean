module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.Across

/-!
# Swapping two rows in a flat array
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

open Execution Borrow

variable {n : ℕ} {I : Type} [Fintype I] [Address I]

def positions (i j : Fin n) (h : i ≠ j) : (I ⊕ I) ↪ Fin n × I where
  toFun
    | .inl a => (i,a)
    | .inr a => (j,a)
  inj' := by
    rintro (a|a) (b|b) he <;> simp_all [Ne.symm h]

def swap (I : Type) [Fintype I] [Address I] (i j : Fin n) : Code (Fin n × I) :=
  if h : i = j then [] else Code.onWires (positions i j h) (swapRows I)

theorem swap_length (I : Type) [Fintype I] [Address I] (i j : Fin n) :
    (swap I i j).length ≤ 3 * Fintype.card I := by
  unfold swap
  split
  · exact Nat.zero_le _
  rw [Code.length_onWires]
  exact swapRows_length _

theorem swap_moves [DecidableEq I] (i j : Fin n) (x : Fin n → Bits I) :
    Moves (swap I i j) (Function.uncurry x) (Function.uncurry (x ∘ Equiv.swap i j)) := by
  unfold swap
  split
  next he => subst j; simp
  next h =>
    apply Moves.onWires
    · convert swapRows_moves (x i) (x j) using 1
      · funext a
        cases a <;> rfl
      funext a
      cases a <;> simp [positions]
    rw [rest_eq_iff]
    rintro ⟨k,a⟩ hk
    have hi : k ≠ i := by rintro rfl; exact hk ⟨.inl a,rfl⟩
    have hj : k ≠ j := by rintro rfl; exact hk ⟨.inr a,rfl⟩
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]

end CoulombDynamics.Workspace.Routing
