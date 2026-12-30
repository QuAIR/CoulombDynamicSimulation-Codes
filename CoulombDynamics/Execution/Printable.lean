module

public import CoulombDynamics.Execution.Control
public import CoulombDynamics.Execution.Source
public import CoulombDynamics.Uniform.Height

/-!
# Bit size of the source expressions is stable under coherent control
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Model Matrix

open CoulombDynamics.Uniform

def Scaled (w : ℕ) (θ : ℝ) : Prop :=
  Height w θ ∨ ∃ t : ℝ, Height w t ∧ θ = t * Real.pi

namespace Scaled

variable {u w : ℕ} {θ : ℝ}

theorem pi (w : ℕ) : Scaled w Real.pi :=
  .inr ⟨1,Height.one w,(one_mul _).symm⟩

theorem mono (h : Scaled u θ) (hu : u ≤ w) : Scaled w θ := by
  rcases h with h|⟨t,h,h'⟩
  · exact .inl (h.mono hu)
  exact .inr ⟨t,h.mono hu,h'⟩

theorem neg (h : Scaled w θ) : Scaled w (-θ) := by
  rcases h with h|⟨t,h,rfl⟩
  · exact .inl h.neg
  exact .inr ⟨-t,h.neg,(neg_mul _ _).symm⟩

theorem half (h : Scaled w θ) : Scaled (w+1) (θ/2) := by
  have h₂ : Height 1 2 := by simpa using Height.of_nat (w:=1) 2 (by decide)
  rcases h with h|⟨t,h,rfl⟩
  · exact .inl (h.div h₂)
  exact .inr ⟨t/2,h.div h₂,by ring⟩

end Scaled

def Pulse.Printable (w : ℕ) (a : Pulse) : Prop :=
  Height w a.axis.probability ∧ Scaled w a.angle

namespace Pulse.Printable

variable {w v : ℕ} {a : Pulse}

theorem mono (h : Printable w a) (hw : w ≤ v) : Printable v a :=
  ⟨h.1.mono hw,h.2.mono hw⟩

theorem inverse (h : Printable w a) : Printable w a.inverse := ⟨h.1,h.2.neg⟩

theorem half (h : Printable w a) : Printable (w+1) a.half :=
  ⟨h.1.mono (Nat.le_succ _),h.2.half⟩

theorem flip (w : ℕ) : Printable w notPulse := ⟨Height.zero _,Scaled.pi _⟩

theorem phase {θ : ℝ} (h : Height w θ) : Printable w (phasePulse θ) :=
  ⟨Height.one _,.inl h⟩

theorem sign (w : ℕ) : Printable w (phasePulse Real.pi) := ⟨Height.one _,Scaled.pi _⟩

end Pulse.Printable

variable {W V : Type} {u w : ℕ}

def Instruction.pulse : Instruction W → Pulse
  | .one _ a | .two _ _ _ _ a => a

@[simp] theorem Instruction.map_pulse (e : W ↪ V) (x : Instruction W) :
    (x.map e).pulse = x.pulse := by cases x <;> rfl

@[simp] theorem Instruction.inverse_pulse (x : Instruction W) :
    x.inverse.pulse = x.pulse.inverse := by cases x <;> rfl

def Code.Printable (w : ℕ) (p : Code W) : Prop := ∀ i ∈ p, Pulse.Printable w i.pulse

namespace Code.Printable

variable {p q : Code W}

theorem mono (h : Printable u p) (hu : u ≤ w) : Printable w p := fun i hi => (h i hi).mono hu

@[simp] theorem nil : Printable w ([] : Code W) := by simp [Printable]

theorem cons {i : Instruction W} (hi : Pulse.Printable w i.pulse) (h : Printable w p) :
    Printable w (i::p) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · exact hi
  exact h _ hj

theorem append (hp : Printable w p) (hq : Printable w q) : Printable w (p++q) := by
  intro i hi
  exact (List.mem_append.mp hi).elim (hp i) (hq i)

theorem flatMap {I : Type} (l : List I) {f : I → Code W} (h : ∀ i, Printable w (f i)) :
    Printable w (l.flatMap f) := by
  intro i hi
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hi
  exact h j _ hj

theorem inverse (hp : Printable w p) : Printable w (Code.inverse p) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  rw [Instruction.inverse_pulse]
  exact (hp _ (List.mem_reverse.mp hj)).inverse

theorem onWires (hp : Printable w p) (e : W ↪ V) : Printable w (Code.onWires e p) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  rw [Instruction.map_pulse]
  exact hp _ hj

theorem control (hp : Printable w p) (b : Bit) : Printable (w+1) (Code.control b p) := by
  intro i hi
  obtain ⟨j,hj,hi⟩ := List.mem_flatMap.mp hi
  have h := hp _ hj
  cases j with
  | one t a =>
    obtain rfl := List.mem_singleton.mp hi
    exact h.mono (Nat.le_succ _)
  | two t c htc s a =>
    simp only [controlGate,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact h.half
    · exact Pulse.Printable.flip _
    · exact h.half.inverse
    · exact Pulse.Printable.flip _
    · exact h.half

end Code.Printable

end CoulombDynamics.Execution
