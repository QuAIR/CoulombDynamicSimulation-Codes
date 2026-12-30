module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.ShiftWalk
public import CoulombDynamics.Workspace.Routing.Emit

/-!
# A bounded stream for stable partition

The outer loop directly addresses one internal segment of the postorder
traversal. The sum of the segment widths, rather than a product of
the number of nodes and the largest width, controls the total work.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Routing.Passes

open Execution CoulombDynamics.Uniform
set_option synthInstance.maxSize 2048

variable {n u m w : ℕ} {X J : Type} [Fintype X] [DecidableEq X]

def crossRate (w c : ℕ) := 3*reversalRate (endpointsBudget w) w c + 2

def crossWalk (n : ℕ) [NeZero n] (w u : ℕ) (I : Type) [Fintype I] [Address I] :
    Walk n (crossRate w (Fintype.card I)) 10 (cross n w u I) :=
  (((reverseInterval (leftRun w u) n I).chain (reverseInterval (rightRun w u) n I)).append
    (reverseInterval (bothRuns w u) n I)).mono le_rfl (by unfold crossRate; omega) (by decide)

def countRate (m w : ℕ) := tickCost m w + 2

def count [Fintype J] [Address J] (w : ℕ) (s : J → Guard X m) (hn : Fintype.card J ≤ n) :
    Walk n (countRate m w) 1 (countCode w s) :=
  Walk.scan _ (fun i => tick w (s i)) (fun _ => tick_length _ _) hn

def captureRate (m w : ℕ) := 2*countRate m (w+1)+1

def counts (s : Fin u → Guard X m) (t : Fin (n-u) → Guard X m) (hu : u ≤ n) (w : ℕ) :
    Walk n (captureRate m w) 2 (capture s t w) :=
  (((count (w+1) s (by simpa using hu)).embed (registerAt false)).chain
    ((count (w+1) t (by simp)).embed (registerAt true))).mono le_rfl
    (by unfold captureRate; omega) le_rfl

def mergeRate (m w c : ℕ) := 2*captureRate m w + crossRate w c + 2

def merge [NeZero n] (s : Fin u → Guard X m) (t : Fin (n-u) → Guard X m) (hu : u ≤ n)
    (w : ℕ) (I : Type) [Fintype I] [Address I] :
    Walk n (mergeRate m w (Fintype.card I)) 12 (fuse s t w I) :=
  let a := (counts s t hu w).embed (Function.Embedding.inr (α:=Fin n × I))
  ((a.append ((crossWalk n w u I).embed middleAt)).append a.adjoint).mono
    le_rfl (by unfold mergeRate; omega) (by decide)

def node (s : Fin n → Guard X m) (w : ℕ) (I : Type) [Fintype I] [Address I] (v : Segment n) :
    Walk v.width (mergeRate m w (Fintype.card I)) 12 (v.emit I w s) :=
  if hv : 1 < v.width then
    letI : NeZero v.width := ⟨by omega⟩
    let h := halfBound v.width
    let f := s ∘ v.addr
    ((merge (n:=v.width) (f ∘ firstAt h) (f ∘ lastAt h) h w I).embed
      (subarray v.addr)).cast (by rw [Segment.emit, dite_eq_left hv])
  else
    ((Walk.leaf v.width (le_refl ([] : Code (ArrayWires n I X m w)).length)).mono
      le_rfl (by unfold mergeRate; simp) (by decide)).cast (by rw [Segment.emit, dite_eq_right hv])

def partitionRate (m w c : ℕ) := (w+1)*mergeRate m w c + 1

theorem work (h : n ≤ 2^w) :
    ∑ j : Fin (n-1), (Segment.locate w (Segment.full n) j.val).width ≤ w*n := by
  have he := Segment.work w (Segment.full n)
  rw [Segment.table (Segment.full n) h,List.map_map,← List.ofFn_eq_map,List.sum_ofFn] at he
  exact he

def divide (s : Fin n → Guard X m) (w : ℕ) (I : Type) [Fintype I] [Address I] (h : n ≤ 2^w) :
    Walk n (partitionRate m w (Fintype.card I)) 13 (partition w I s) :=
  (Walk.variableRows
    (f:=fun j : Fin (n-1) => (Segment.locate w (Segment.full n) j.val).emit I w s)
    (fun _ => node s w I _) (Nat.sub_le _ _) (work h)).cast (Segment.flat I w s h).symm

end CoulombDynamics.Workspace.Routing.Passes
