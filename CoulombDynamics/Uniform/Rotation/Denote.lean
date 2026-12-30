module

public import CoulombDynamics.Uniform.Rotation.Encoding
public import CoulombDynamics.Uniform.Coefficients.Prepare

/-!
# Decoding an exact logical instruction from the same integer fields
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Rotation

open Execution Model Matrix CoulombDynamics.Partition

open Coefficients CoulombDynamics.Frame

variable {W : Type} {b w : ℕ} {s : Script} {a : Pulse}

def Script.pulse (s : Script) : Pulse := ⟨(asCoin s.mass).axis,
  if s.piScale then s.angle.eval.value * Real.pi else s.angle.eval.value⟩

theorem Script.pulse_eq (h : s.Matches a) : s.pulse = a := by
  have h₁ : asCoin s.mass = coinOf a.axis := asCoin_eq h.1
  have ha : (coinOf a.axis).axis = a.axis := by
    have hv : (coinOf a.axis).axis.probability = a.axis.probability := rfl
    have ext : ∀ x y : Axis, x.op = y.op → x.probability = y.probability → x = y := by
      rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ h₁ h₂
      simp only at h₁ h₂
      congr
    exact ext _ _ (realized _) hv
  rw [Script.pulse,h₁,ha,h.2]

def denote (s : Source W) : Instruction W :=
  match s.1 with
  | .unary i => .one i s.2.pulse
  | .binary i j h v => .two i j h v s.2.pulse

def interpret (s : Source W) := (denote s).gate

def finiteGate (b : ℕ) (s : Source W) := (read (generate b s)).gate

theorem denote_eq {i : Instruction W} (h : s.Matches (original i)) :
    denote (shape i,s) = i := by
  cases i <;> simp only [original] at h <;> simp only [denote,shape,s.pulse_eq h]

theorem approximate_eq (s : Source W) (b : ℕ) :
    read (generate b s) = approximate (denote s) (s.2.sample b) := by
  rcases s with ⟨_|_,_⟩ <;> rfl

def Admitted (w : ℕ) (s : Source W) : Prop :=
  s.2.price ≤ 4*w+8 ∧ s.2.Matches (original (denote s))

theorem describe_gate {g : Gate W}
    (h : ∃ i : Instruction W, i.gate = g ∧ Pulse.Printable w i.pulse) :
    ∃ s : Source W, interpret s = g ∧ Admitted w s := by
  obtain ⟨i,rfl,hi⟩ := h
  obtain ⟨s,hc,hs⟩ := script hi
  have he : original i = i.pulse := by cases i <;> rfl
  rw [← he] at hs
  exact ⟨(shape i,s),by rw [interpret,denote_eq hs],hc,by rw [denote_eq hs]; exact hs⟩

theorem finite_pointwise [Fintype W] [DecidableEq W] {t : List (Source W)}
    (h : ∀ s ∈ t, Admitted w s) (b : ℕ) :
    Execution.Pointwise (unitError b) (t.map interpret) (t.map (finiteGate b)) := by
  induction t with
  | nil => exact .nil
  | cons s t ih =>
    obtain ⟨v,hv⟩ := Script.sampled (h _ List.mem_cons_self).2 b
    rw [List.map_cons,List.map_cons,finiteGate,approximate_eq,hv]
    exact .cons (support_eq _ _) (gate_bound _ _) (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

theorem run_map (t : List (Source W)) (b : ℕ) :
    run (t.map (generate b)) = t.map (finiteGate b) := by
  simp only [run,Code.compile,List.map_map]
  rfl

end CoulombDynamics.Uniform.Rotation
