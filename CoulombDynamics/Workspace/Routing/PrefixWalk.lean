module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.Prefix
public import CoulombDynamics.Workspace.Routing.Stride
public import CoulombDynamics.Uniform.Stream.Pass

/-!
# Generating the reversible scan by indexed levels

The outer counter addresses the level's private storage. At each level
three passes enumerate the copy, local computation and exchange cells.
The final reverse walk uses the original embeddings in reverse order.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Routing

set_option synthInstance.maxSize 2048

open Execution Borrow CoulombDynamics.Uniform

variable {A D U W I : Type} [Fintype A] [Address A] [Fintype D] [Address D] [Fintype I] [Address I] {n r : ℕ}

def acrossWalk (n : ℕ) (e : I → U ↪ W) (p : I → Code U)
    (h : ∀ i, (p i).length ≤ r) (hn : Fintype.card I ≤ n) :
    Walk n (r+2) 1 (across e p) :=
  Walk.scan n (fun i => Code.onWires (e i) (p i))
    (fun i => (Code.length_onWires _ _).le.trans (h i)) hn

def copyWalk (D : Type) [Fintype D] [Address D] : Walk (Fintype.card D) 3 1 (copyRows D) :=
  acrossWalk _ twins (fun _ => xorBit (.inr ()) (.inl ()) (by simp))
    (fun _ => le_rfl) le_rfl

def swapWalk (D : Type) [Fintype D] [Address D] : Walk (Fintype.card D) 5 1 (swapRows D) :=
  acrossWalk _ twins (fun _ => swapBits (.inl ()) (.inr ()))
    (fun _ => swapBits_length _ _) le_rfl

def xorWalk {p : Code (D ⊕ U)} {d z : ℕ} (x : Walk n r d p)
    (h : Fintype.card D ≤ z*n) :
    Walk n (2*r+(z+1)*3+2) (max d 1+2) (xorPass p) :=
  (((x.embed live).append (((copyWalk D).scale h).embed save)).append
    (x.embed live).adjoint).mono le_rfl (by omega) (by omega)

variable [DecidableEq A] (p : Network (A ⊕ A) A) [NeZero n]

def levelRate (c a : ℕ) := (a+1)*3 + (2*c+a+2) + 1 + (a+1)*5 + 1

def prefixRate (c a k : ℕ) := 2*(k * levelRate c a+1)+(a+1)*3+2

def levelWalk (n r : ℕ) [NeZero n] :
    Walk n (levelRate p.cost (Fintype.card A)) 3 (level p n r) :=
  let h : Fintype.card (Block n A) ≤ Fintype.card A * n := by simp [Block,mul_comm]
  let a := ((copyWalk _).scale h).embed (copyAt p n)
  let b := acrossWalk n (combineAt p r) (fun i => jointCode p (r ≤ i.val))
    (fun _ => joint_length p _) (Fintype.card_fin n).le
  let c := ((swapWalk _).scale h).embed (nextAt p n)
  (a.chain b).append c

theorem unroll_levels (n : ℕ) [NeZero n] (l : List ℕ) :
    levels p n l = (List.finRange l.length).flatMap fun j =>
      Code.onWires (historyAt j) (level p n (l.get j)) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [levels,ih]
    simp only [List.length_cons,List.finRange_succ,List.flatMap_cons,List.flatMap_map,
      List.get_cons_zero,List.get_cons_succ']
    congr 1
    unfold Code.onWires
    rw [List.map_flatMap]
    apply List.flatMap_congr
    intro j _
    rw [← Code.onWires,← Code.onWires,← Code.onWires,remap_twice,history_next]

def levelsWalk (n : ℕ) [NeZero n] (l : List ℕ) :
    Walk n (l.length * levelRate p.cost (Fintype.card A)+1) 4 (levels p n l) :=
  (Walk.loop (fun i : Fin l.length =>
    (levelWalk p n (l.get i)).embed (historyAt i))).cast (unroll_levels p n l).symm

def prefixWalk (n k : ℕ) [NeZero n] :
    Walk n (prefixRate p.cost (Fintype.card A) k) 6 (prefixCircuit p n k) :=
  (xorWalk (levelsWalk p n (steps k))
    (show Fintype.card (Block n A) ≤ Fintype.card A * n by simp [Block,mul_comm])).mono
      le_rfl (by rw [steps_length,prefixRate]) le_rfl

end CoulombDynamics.Workspace.Routing
