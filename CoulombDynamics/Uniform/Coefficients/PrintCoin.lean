module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Uniform.Coefficients.Budget
public import CoulombDynamics.Workspace.PrintPhase

/-!
# Integer descriptions for every coin in the selector
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Coefficients

open CoulombDynamics.Partition Formula

open Execution Workspace

noncomputable section

variable {w K n : ℕ} {u : Settings} {L : SignalPlan K}

theorem asCoin_printable {p : Formula} (hc : p.cost ≤ w) :
    Pulse.Printable w (asCoin p).pulse := by
  refine ⟨?_,Scaled.pi _⟩
  change Height w (min 1 (max 0 p.eval.value))
  rcases le_total 1 (max 0 p.eval.value) with h|h
  · rw [min_eq_left h]
    exact Height.one _
  rw [min_eq_right h]
  exact (Height.zero w).max (p.height.mono hc)

theorem stairs_printable (d : Fin n → Formula) (h : ∀ i, (d i).cost ≤ w) (m : ℕ) (hm : m ≤ n) :
    Code.Printable w (stairs d m hm) := by
  induction m with
  | zero => exact .nil
  | succ m ih =>
    rw [stairs]
    apply (ih (by omega)).append
    apply Code.Printable.cons _ .nil
    simp only [Wall.step]
    split <;> exact asCoin_printable (h _)

theorem hadamards (W : Type) [Fintype W] [Address W] : Code.Printable 1 (Leaf.hadamardAll W) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  refine ⟨?_,Scaled.pi _⟩
  change Height 1 (1/2)
  have ht : Height 1 2 := by simpa using binary_place 1
  exact (Height.one 0).div ht

theorem Settings.emit_printable (hu : u.cost K ≤ w) (hw : 1 ≤ w)
    (D S : Type) [Fintype S] [Address S] (b : Bool) : Code.Printable w (u.emit D S K b) := by
  have hh := (hadamards S).mono hw
  have ht := stairs_printable (u.level K) (fun j => (u.cost_level K j).trans hu) (K+1) le_rfl
  have hc := asCoin_printable ((u.cost_active K).trans hu)
  unfold emit Tag.add
  exact .append (((((hh.onWires _).onWires _).append (ht.onWires _)).onWires _).onWires _)
    (.cons hc .nil)

theorem prepare_printable (h : u.agrees L) (hu : u.cost K ≤ w) (hw : 1 ≤ w)
    (D S : Type) [Fintype S] [Address S] (b : Bool) :
    Code.Printable w (L.prepare D S b) := by
  rw [← Settings.emit_eq h]
  exact Settings.emit_printable hu hw _ _ _

end

end CoulombDynamics.Uniform.Coefficients
