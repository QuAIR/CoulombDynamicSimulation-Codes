module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Uniform.Stream.Pass
public import CoulombDynamics.Workspace.Routing.Controllers
public import CoulombDynamics.Workspace.Routing.Reversal

/-!
# Row streams for controlled rotations and interval reversals

The two reflection planes use the direct orbit enumeration. Only the
swap of one row and the computation of one guard are local leaves.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Routing.Passes

open Execution CoulombDynamics.Uniform

variable {n m w r d : ℕ} {X I D W : Type}

def planePass (c : Fin n) (p : Fin n → Fin n) (he : p = fun i => c-i)
    (f : Fin n → Code W) (hf : ∀ i, (f i).length ≤ r) :
    Walk n (r+2) 1 (sequential f (orbits p)) :=
  (Walk.rows n (f:=fun i => f (leaders c i)) (fun i => Walk.leaf 0 (hf _))
    (by unfold pairCount; omega)).cast (by
      rw [sequential,he,reflection_orbits,List.flatMap_map])

variable [Fintype X] [DecidableEq X] [Fintype I] [Address I]

def planeWalk (I : Type) [Fintype I] [Address I] (c : Fin n) :
    Walk n (3*Fintype.card I+2) 1 (plane I (fun i => c-i)) :=
  planePass c _ rfl _ (fun _ => swap_length ..)

def glideRate (d : ℕ) := (3*d+2)+(3*d+2)+1

def glideWalk [NeZero n] (I : Type) [Fintype I] [Address I] (c : Fin n) :
    Walk n (glideRate (Fintype.card I)) 2 (glide I c) :=
  (planeWalk I c).chain (planeWalk I 0)

def activate (m r : ℕ) := 2*(2*m+2)+r*5+2

def active (n : ℕ) (g : Guard X m) {p : Code D} (x : Walk n r d p) :
    Walk n (activate m r) (d+2) (g.control p) :=
  let a := (Walk.leaf n g.compute_length).embed (Function.Embedding.inr (α:=D))
  ((a.append (x.atBit (.inr (.inl ())) 1)).append a.adjoint).mono le_rfl
    (by unfold activate; omega) (by omega)

def shiftRate (m w d : ℕ) := w * activate m (glideRate d) + 1

def shift (g : Fin w → Guard X m) (n : ℕ) [NeZero n] (I : Type) [Fintype I] [Address I] :
    Walk n (shiftRate m w (Fintype.card I)) 5 (slide g n I) :=
  (Walk.each (Address.entries _) (digitStep (n:=n) g I)
    (fun i => active n (g i) (glideWalk I _))).mono le_rfl (by simp [shiftRate]) le_rfl

variable [NeZero n]

def stripRate (m d : ℕ) := 4*m+2+15*d+2

def strip (e : Endpoints X m w) (n : ℕ) [NeZero n] (I : Type) [Fintype I] [Address I] (odd : Bool) :
    Walk n (stripRate (endBudget m w) (Fintype.card I)) 1 (e.flipStrip n I odd) :=
  planePass _ _ (turn_reflection odd) _ (fun i =>
    ((e.test odd i).control_length (swap I i (turn odd i))).trans (by
      have := swap_length I i (turn odd i)
      omega))

def reversalRate (m w d : ℕ) :=
  2*shiftRate (endBudget m w) w d + 2*stripRate (endBudget m w) d + 3

def reverseInterval (e : Endpoints X m w) (n : ℕ) [NeZero n] (I : Type) [Fintype I] [Address I] :
    Walk n (reversalRate m w (Fintype.card I)) 8 (e.reversal n I) :=
  let x := shift e.center n I
  (((x.append (strip e n I false)).append (strip e n I true)).append x.adjoint).mono
    le_rfl (by unfold reversalRate; omega) (by decide)

end CoulombDynamics.Workspace.Routing.Passes
