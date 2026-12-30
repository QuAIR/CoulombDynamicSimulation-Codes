module

public import CoulombDynamics.Returns.Streaming.Clusters

/-!
# Streaming a block of closely spaced outputs for one active simulation
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns.Streaming

open Execution Fermion Model FinalTime.Builder

open CoulombDynamics.Uniform

variable {n m g w k r N c : ℕ} {a h : ℝ} {l : Run n m g (w+1)}
  {Y : DataProgram n m g w → Prop}

variable {α : Type} {q : DataProgram n m g w}

def delayWalk (f : Segment (Register n m g (w+1)) → List α)
    (hr : r ≤ N) (hf : (f ⟨a,[tick n m g w]⟩).length ≤ 2) :
    Walk N 4 1 ((delays n m g w a r).flatMap f) := by
  let z : Segment (Register n m g (w+1)) := ⟨a,[tick n m g w]⟩
  let g₀ := fun _ : Fin r => z
  refine (Walk.rows N (f:=fun i : Fin r => f (g₀ i)) (fun _ => Walk.leaf 0 hf) hr).cast ?_
  rw [← List.flatMap_map g₀ f]
  simp [delays,g₀,z]

def groupWalk (h a : ℝ) (hr : r ≤ N) (x : Walk N c c q) :
    Walk N (c+10) (c+10) (group h a r q).word := by
  let y : Walk N c c (reserve q) := x.onWires _
  let z := Walk.leaf N (p:=[tick n m g w]) (le_refl 1)
  let t := delayWalk (n:=n) (m:=m) (g:=g) (w:=w) (a:=a) Segment.gates hr (by simp)
  exact ((y.append z).append t).mono le_rfl (by omega) (by omega)

def markedWalk (h a : ℝ) (hr : r ≤ N) (x : Walk N c c q) :
    Walk N (c+11) (c+11) (marked (group h a r q)) := by
  let y : Walk N c c (reserve q) := x.onWires _
  let z := Walk.leaf N (p:=[tick n m g w]) (le_refl 1)
  let u := (y.append z).mono le_rfl le_rfl (show max c 0+1 ≤ c+2+1 by omega)
  let t := delayWalk (n:=n) (m:=m) (g:=g) (w:=w) (a:=a)
    (fun z => z.gates.map some ++ [none]) hr (by simp)
  exact ((addMarker u).append t).mono le_rfl (by omega) (by omega)

theorem outerWalk (hs : Series h a r Y k l) (f : Segment (Register n m g (w+1)) → List α)
    (hx : ∀ q, Y q → Nonempty (Walk N c c ((group h a r q).flatMap f))) (hn : 1 ≤ N) :
    Nonempty (Walk (k*N) (2*c+1) (2*c+1) (l.flatMap f)) := by
  obtain ⟨p,hp,rfl⟩ := groups hs
  rw [List.flatMap_assoc]
  refine ⟨?_⟩
  let y (i : Fin k) := (hx (p i) (hp i)).some
  exact (Walk.variableRows (u:=fun _ : Fin k => N)
    (f:=fun i => (group h a r (p i)).flatMap f) (k:=1) y
    (Nat.le_mul_of_pos_right k hn) (by simp)).mono le_rfl le_rfl (by omega)

end CoulombDynamics.Returns.Streaming
