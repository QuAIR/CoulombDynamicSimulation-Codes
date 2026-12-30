module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.Orbit

/-!
# Fixed cyclic translations and selected reflections

A fixed rotation is two involutions. Choosing each of the binary shift
digits independently uses a single shared pool of control wires.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

open Execution Borrow Fin.NatCast

variable {n m w : ℕ} {I X : Type} [Fintype I] [Address I]

def plane (I : Type) [Fintype I] [Address I] (p : Fin n → Fin n) : Code (Fin n × I) :=
  sequential (fun i => swap I i (p i)) (orbits p)

theorem plane_length (I : Type) [Fintype I] [Address I] (p : Fin n → Fin n) :
    (plane I p).length ≤ n * (3*Fintype.card I) :=
  orbit_length p _ (fun _ => swap_length ..)

variable [DecidableEq I]

theorem plane_moves {p : Fin n → Fin n} (hp : Function.Involutive p) (x : Fin n → Bits I) :
    Moves (plane I p) (Function.uncurry x) (Function.uncurry (x ∘ p)) := by
  have h := orbit_moves (P:=fun _ => True) hp (fun _ => Iff.rfl)
    (fun i => swap I i (p i)) Function.uncurry
    (fun i _ y => by simp only [ite_true]; exact swap_moves _ _ _) x
  rw [show mask p (fun _ => True) = p by funext; simp [mask]] at h
  exact h

variable [Fintype X] [DecidableEq X]

def selectedPlane (I : Type) [Fintype I] [Address I] (p : Fin n → Fin n) (g : Fin n → Guard X m) :
    Code (ControlledWires (Fin n × I) X m) :=
  sequential (fun i => (g i).control (swap I i (p i))) (orbits p)

theorem selectedPlane_length (I : Type) [Fintype I] [Address I] (p : Fin n → Fin n) (g : Fin n → Guard X m) :
    (selectedPlane I p g).length ≤ n * (4*m+2+15*Fintype.card I) := by
  refine orbit_length p _ (fun i => ((g i).control_length _).trans ?_)
  have := swap_length I i (p i)
  omega

theorem selectedPlane_moves {p : Fin n → Fin n} (hp : Function.Involutive p)
    {P : Fin n → Prop} (hP : ∀ j, P (p j) ↔ P j) (g : Fin n → Guard X m)
    (z : Bits X) (h : ∀ i, i < p i → ((g i).bit z = 1 ↔ P i)) (x : Fin n → Bits I) :
    Moves (selectedPlane I p g) (triple (Function.uncurry x) z 0)
      (triple (Function.uncurry (x ∘ mask p P)) z 0) := by
  apply orbit_moves hp hP (fun i => (g i).control (swap I i (p i)))
    (fun y => triple (Function.uncurry y) z 0) _ x
  intro i hi y
  split
  next h₁ => exact (g i).active z ((h i hi).mpr h₁) (swap_moves _ _ _)
  next h₁ => exact (g i).idle z (mt (h i hi).mp h₁) _ _

variable [NeZero n]

def glide (I : Type) [Fintype I] [Address I] (c : Fin n) : Code (Fin n × I) :=
  plane I (fun i => c-i) ++ plane I (fun i => 0-i)

theorem glide_length (I : Type) [Fintype I] [Address I] (c : Fin n) :
    (glide I c).length ≤ 6*n*Fintype.card I := by
  rw [glide,List.length_append]
  exact (Nat.add_le_add (plane_length _ _) (plane_length _ _)).trans_eq (by ring)

theorem glide_moves (c : Fin n) (x : Fin n → Bits I) :
    Moves (glide I c) (Function.uncurry x) (Function.uncurry (fun i => x (i+c))) := by
  have hh (a : Fin n) : Function.Involutive (fun i => a-i) := fun i => sub_sub_cancel a i
  have hm := (plane_moves (hh c) x).append (plane_moves (hh 0) _)
  simpa only [glide,Function.comp_def,zero_sub,sub_neg_eq_add,add_comm c] using hm

end CoulombDynamics.Workspace.Routing
