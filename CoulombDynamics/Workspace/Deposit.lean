module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.CopyRows
public import CoulombDynamics.Execution.Recode

/-!
# Loading a fixed classical mask and moving the data in constant depth
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Deposit

open Execution Borrow Routing

variable {D W : Type}

def contact (w : W) : Unit ↪ W := ⟨fun _ => w,fun _ _ _ => Subsingleton.elim _ _⟩

theorem contact_apart (a b : W) (h : a ≠ b) : Apart (contact a) (contact b) :=
  fun _ _ => h

def pulse (b : Bit) : Code Unit := if b = 0 then [] else [.one () notPulse]

theorem pulse_length (b : Bit) : (pulse b).length ≤ 1 := by fin_cases b <;> decide

theorem pulse_moves (b : Bit) : Moves (pulse b) 0 (fun _ => b) := by
  fin_cases b
  · exact Moves.nil _
  change Moves [.one () notPulse] 0 (fun _ => 1)
  convert Moves.single (x:=(0:Bits Unit)) (t:=()) using 1
  funext u
  cases u
  rfl

variable [Fintype W] [Address W] [DecidableEq W] [Fintype D] [Address D] [DecidableEq D]

def mask (a : Bits W) : Code W := across contact (fun w => pulse (a w))

omit [DecidableEq W] in
theorem mask_length (a : Bits W) : (mask a).length ≤ Fintype.card W := by
  simpa only [mask,mul_one] using across_length contact (fun w => pulse (a w))
    (fun _ => pulse_length _)

theorem mask_depth (a : Bits W) : RunsIn (Code.compile (mask a)) 1 :=
  across_depth _ _ contact_apart (fun _ => pulse_length _)

theorem mask_moves (a : Bits W) : Moves (mask a) 0 a := by
  refine across_moves _ _ contact_apart (fun w => pulse_moves (a w)) ?_
  exact fun w h => False.elim (h w ⟨(),rfl⟩)

def ports (j : D ↪ W) : D ⊕ D ↪ D ⊕ W :=
  Function.Embedding.sumMap (Function.Embedding.refl _) j

def load (j : D ↪ W) (a : Bits W) : Code (D ⊕ W) :=
  Code.onWires .inr (mask a) ++ Code.onWires (ports j) (swapRows D)

omit [DecidableEq W] [DecidableEq D] in
theorem load_length (j : D ↪ W) (a : Bits W) :
    (load j a).length ≤ Fintype.card W + 3*Fintype.card D := by
  simp only [load,List.length_append,Code.length_onWires]
  exact Nat.add_le_add (mask_length a) (swapRows_length D)

theorem load_depth (j : D ↪ W) (a : Bits W) : RunsIn (Code.compile (load j a)) 4 := by
  rw [load,Code.compile_append,Code.compile_onWires,Code.compile_onWires]
  exact ((mask_depth a).map _).serial ((swapRows_depth D).map _)

theorem load_moves (j : D ↪ W) (a : Bits W) (x : Bits D) (y : Bits W)
    (h₁ : a ∘ j = 0) (h₂ : y ∘ j = x) (h₃ : rest j y = rest j a) :
    Moves (load j a) (Sum.elim x 0) (Sum.elim 0 y) := by
  apply Moves.append (y:=Sum.elim x a)
  · apply Moves.onWires
    · exact mask_moves a
    funext i
    obtain ⟨w,hw⟩ := i
    rcases w with d|w
    · rfl
    exact False.elim (hw ⟨w,rfl⟩)
  apply Moves.onWires
  · have l : Sum.elim x a ∘ ports j = Sum.elim x 0 := by
      funext i
      cases i with
      | inl d => rfl
      | inr d => exact congrFun h₁ d
    have r : Sum.elim (0:Bits D) y ∘ ports j = Sum.elim (0:Bits D) x := by
      funext i
      cases i with
      | inl d => rfl
      | inr d => exact congrFun h₂ d
    rw [l,r]
    exact swapRows_moves x 0
  funext i
  obtain ⟨w,hw⟩ := i
  rcases w with d|w
  · exact False.elim (hw ⟨.inl d,rfl⟩)
  exact congrFun h₃ ⟨w,fun ⟨d,hd⟩ => hw ⟨.inr d,congrArg Sum.inr hd⟩⟩

end CoulombDynamics.Workspace.Deposit
