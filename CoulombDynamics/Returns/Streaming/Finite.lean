module

public import CoulombDynamics.Returns.Streaming.Synchronous
public import CoulombDynamics.Uniform.Stream.ReturnTimes

/-!
# Finite output encodings of the marked gate stream
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns.Streaming

open Execution Fermion Model FinalTime.Builder

open CoulombDynamics.Frame
open FinalTime (operationError operationBits)

variable {n m g w L : ℕ} {P : Parameters} {ε : ℝ} {b : Picture} {gaps : List ℝ} {r s : Overhead}

def FiniteProgram (P : Parameters) (n m g : ℕ) (b : Picture) (ε : ℝ)
    (gaps : List ℝ) (w : ℕ) (r s : Overhead) (L : ℕ) : Prop :=
  let G := returnBound (r L) n m gaps.length P gaps.sum
  let a := operationBits r L+1
  ∃ l : Run n m g w, RunSpec P b ε gaps G l ∧ Traffic P gaps.length gaps.sum r s L l ∧
    ∃ k : Run n m g w, Rendering P gaps.length gaps.sum r s L a (s L) l k ∧
      Encoded a (s L) k ∧ Edits (unitError a) l k ∧
      RunSpec P b ε gaps G k ∧
      ∀ u, Edits (unitError a) k u → RunSpec P b ε gaps G u

theorem StreamImplementation.finite
    (h : StreamImplementation P n m g b ε (operationError r L) gaps w r s L) :
    FiniteProgram P n m g b ε gaps w r s L := by
  obtain ⟨l,hl,hr,ht,_⟩ := h
  exact ⟨l,hl,ht,hr.render (a:=operationBits r L) hl ht⟩

end CoulombDynamics.Returns.Streaming
