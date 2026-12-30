module

public import CoulombDynamics.Execution.PrintableGates
public import CoulombDynamics.Uniform.Fraction

/-!
# Carrying the integer words of a pulse through control and inversion
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Model Matrix

open CoulombDynamics.Uniform

/-- A label stores the two scalar words, including the choice between a
rational angle and a rational multiple of π. The equations relate this
data to the analytic definition of an instruction. -/
structure Pulse.Label (w : ℕ) (a : Pulse) where
  mass : Fraction
  angle : Fraction
  pi : Bool
  massFits : mass.Fits w
  angleFits : angle.Fits w
  probability : mass.value = a.axis.probability
  phase_eq : (if pi then angle.value * Real.pi else angle.value) = a.angle

namespace Pulse.Label

variable {w u : ℕ} {a a' : Pulse} {θ : ℝ}

theorem printable (x : Label w a) : a.Printable w := by
  refine ⟨x.probability ▸ x.massFits.height,?_⟩
  rw [← x.phase_eq]
  split
  · exact .inr ⟨_,x.angleFits.height,rfl⟩
  · exact .inl x.angleFits.height

def mono (x : Label w a) (h : w ≤ u) : Label u a :=
  ⟨x.mass,x.angle,x.pi,x.massFits.mono h,x.angleFits.mono h,x.probability,x.phase_eq⟩

def cast (x : Label w a) (h : a = a') : Label w a' :=
  ⟨x.mass,x.angle,x.pi,x.massFits,x.angleFits,by rw [←h]; exact x.probability,
    by rw [←h]; exact x.phase_eq⟩

def inverse (x : Label w a) : Label w a.inverse :=
  ⟨x.mass,x.angle.negative,x.pi,x.massFits,x.angleFits.negative,x.probability,by
    change _ = -a.angle
    rw [← x.phase_eq,Fraction.negative_value]
    split <;> ring⟩

def half (x : Label w a) : Label (w+1) a.half :=
  ⟨x.mass,x.angle.times (Fraction.literal 2).reciprocal,x.pi,x.massFits.mono (Nat.le_succ _),
    x.angleFits.times (Fraction.fits_literal (b:=1) 2 (by decide)).reciprocal,x.probability,by
      change _ = a.angle/2
      rw [← x.phase_eq]
      simp only [Fraction.times_value,Fraction.reciprocal_value,Fraction.literal_value,Int.cast_ofNat]
      split <;> ring⟩

theorem oneFits (w : ℕ) : (Fraction.literal 1).Fits w :=
  Fraction.fits_literal _ (one_le_pow₀ (by decide))

def reflection {d : Axis} {f : Fraction} (hf : f.Fits w) (he : f.value = d.probability) :
    Label w (Pulse.reflection d) :=
  ⟨f,Fraction.literal 1,true,hf,oneFits w,he,by simp [Pulse.reflection]⟩

def flip (w : ℕ) : Label w notPulse :=
  reflection (Fraction.fits_literal 0 (Nat.zero_le _)) (by simp [xAxis])

def phase {v : Fraction} (hv : v.Fits w) (h : v.value = θ) : Label w (phasePulse θ) :=
  ⟨_,v,false,oneFits w,hv,by simp [phasePulse,zAxis],h⟩

def turn {v : Fraction} (hv : v.Fits w) (h : v.value*Real.pi = θ) : Label w (phasePulse θ) :=
  ⟨_,v,true,oneFits w,hv,by simp [phasePulse,zAxis],h⟩

def sign (w : ℕ) : Label w (phasePulse Real.pi) :=
  turn (oneFits w) (by simp)

end Pulse.Label

/-- The operation identifies wires and controls. Its label stores all
the information used by the numerical renderer. -/
structure Tagged (W : Type) (w : ℕ) where
  op : Instruction W
  label : Pulse.Label w op.pulse

namespace Tagged

variable {W V : Type} {w v : ℕ}

def gate (x : Tagged W w) := x.op.gate

def mono (x : Tagged W w) (h : w ≤ v) : Tagged W v := ⟨x.op,x.label.mono h⟩

def inverse (x : Tagged W w) : Tagged W w :=
  ⟨x.op.inverse,x.label.inverse.cast x.op.inverse_pulse.symm⟩

def map (e : W ↪ V) (x : Tagged W w) : Tagged V w :=
  ⟨x.op.map e,x.label.cast (x.op.map_pulse e).symm⟩

@[simp] theorem op_mono (x : Tagged W w) (h : w ≤ v) : (x.mono h).op = x.op := rfl
@[simp] theorem op_map (e : W ↪ V) (x : Tagged W w) : (x.map e).op = x.op.map e := rfl
@[simp] theorem op_inverse (x : Tagged W w) : x.inverse.op = x.op.inverse := rfl
@[simp] theorem gate_mono (x : Tagged W w) (h : w ≤ v) : (x.mono h).gate = x.gate := rfl
@[simp] theorem gate_map (e : W ↪ V) (x : Tagged W w) :
    (x.map e).gate = x.gate.map e := x.op.gate_map e
@[simp] theorem gate_inverse (x : Tagged W w) : x.inverse.gate = x.gate.inverse :=
  x.op.inverse_gate

def control (s : Bit) : Tagged W w → List (Tagged (W ⊕ Unit) (w+1))
  | ⟨.one t a,h⟩ => [⟨.two (.inl t) (.inr ()) (by simp) s a,h.mono (Nat.le_succ _)⟩]
  | ⟨.two t c h b a,x⟩ =>
    [⟨.two (.inl t) (.inl c) (by simpa using h) b a.half,x.half⟩,
     ⟨.two (.inl c) (.inr ()) (by simp) s notPulse,.flip _⟩,
     ⟨.two (.inl t) (.inl c) (by simpa using h) b a.half.inverse,x.half.inverse⟩,
     ⟨.two (.inl c) (.inr ()) (by simp) s notPulse,.flip _⟩,
     ⟨.two (.inl t) (.inr ()) (by simp) s a.half,x.half⟩]

@[simp] theorem op_control (s : Bit) (x : Tagged W w) :
    (control s x).map Tagged.op = controlGate s x.op := by
  rcases x with ⟨i,h⟩
  cases i <;> rfl

end Tagged

end CoulombDynamics.Execution
