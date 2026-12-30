module

public import CoulombDynamics.Execution.Labelled
public import CoulombDynamics.Uniform.Rotation.Denote

/-!
# Direct rendering of an instruction carrying source words
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Rotation

open Execution Model Matrix CoulombDynamics.Partition

open Formula

variable {W : Type} {w : ℕ}

def literalPair (x : Fraction) := (int x.num).div (natural x.den)

theorem literalPair_bound {x : Fraction} (h : x.Fits w) :
    (literalPair x).cost ≤ 2*w+4 := by
  rw [literalPair,cost_div,cost]
  have := cost_natural h.2.2
  have := (Nat.clog_le_iff_le_pow (by decide : 1 < (2:ℕ))).mpr h.2.1
  omega

theorem literalPair_value (x : Fraction) : (literalPair x).eval.value = x.value := by
  change ((int x.num).div (natural x.den)).eval.value = (x.num:ℝ) / x.den
  simp

def readLabel {a : Pulse} (x : Pulse.Label w a) : Script :=
  ⟨literalPair x.mass,literalPair x.angle,x.pi⟩

theorem readLabel_price {a : Pulse} (x : Pulse.Label w a) :
    (readLabel x).price ≤ 4*w+8 := by
  change (literalPair x.mass).cost + (literalPair x.angle).cost ≤ _
  have := literalPair_bound x.massFits
  have := literalPair_bound x.angleFits
  omega

theorem readLabel_matches {a : Pulse} (x : Pulse.Label w a) :
    (readLabel x).Matches a := by
  simp only [Script.Matches,readLabel,literalPair_value]
  exact ⟨x.probability,x.phase_eq⟩

/-- Extract the opcode and the two integer pairs at the point of issue. -/
def encodeTag (x : Tagged W w) : Source W := (shape x.op,readLabel x.label)

theorem pack_matches (x : Tagged W w) : (encodeTag x).2.Matches (original x.op) := by
  rw [show original x.op = x.op.pulse by cases x.op <;> rfl]
  exact readLabel_matches x.label

@[simp] theorem denote_pack (x : Tagged W w) : denote (encodeTag x) = x.op :=
  denote_eq (pack_matches x)

@[simp] theorem interpret_pack (x : Tagged W w) : interpret (encodeTag x) = x.gate := by
  rw [interpret,denote_pack]; rfl

theorem pack_admitted (x : Tagged W w) : Admitted w (encodeTag x) := by
  rw [Admitted,denote_pack]
  exact ⟨readLabel_price x.label,pack_matches x⟩

theorem pack_list (t : List (Tagged W w)) :
    (t.map encodeTag).map interpret = t.map Tagged.gate ∧
    ∀ i ∈ t.map encodeTag, Admitted w i := by
  refine ⟨by simp [List.map_map,Function.comp_def],?_⟩
  intro i hi
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
  exact pack_admitted _

end CoulombDynamics.Uniform.Rotation
