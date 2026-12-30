module

public import CoulombDynamics.Execution.Limits
public import Mathlib.Data.List.OfFn
public import QuantumAlg.Core.Base.UnitaryCircuit.NativeWord
-- The public observation of a circuit is opaque across the module boundary.
-- Only definitional equalities between public operations are used below.
import all QuantumAlg.Core.Base.UnitaryCircuit.NativeWord

/-!
# Chronological native words preserve the token and all argument positions
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution.Native

open QuantumAlg

variable {w : ℕ} {W : Type} [Fintype W] [Address W]

abbrev NativeStep := NativeInstruction model OracleModel.empty

/-- The order of the arguments is significant, even if the two sets
of wire addresses happen to be identical. -/
def numbered (a : Gate (Fin w)) : NativeStep :=
  .inl (a.token, List.ofFn fun i => (a.wires i).val)

/-- The complete instruction, including the original operator and the
physical numbers of its one or two arguments. -/
def instruction (a : Gate W) : NativeStep :=
  .inl (a.token, List.ofFn fun i => (Address.number W (a.wires i)).val)

theorem native_sequence (q : Program (Fin w)) :
    (circuit q).nativeWord = q.map numbered := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    change numbered a :: (circuit q).nativeWord = numbered a :: q.map numbered
    rw [ih]

theorem ordered (q : Program W) :
    (circuit (physical q)).nativeWord = q.map instruction := by
  rw [native_sequence,physical,Program.onWires,List.map_map]
  rfl

theorem instruction_injective : Function.Injective (instruction (W:=W)) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ h
  obtain ⟨ht,hw⟩ := Prod.mk.inj (Sum.inl.inj h)
  change a = b at ht
  subst b
  have huv : u = v := by
    ext i
    apply (Address.number W).injective
    exact Fin.ext (congrFun (List.ofFn_injective hw) i)
  rw [huv]

/-- Two equal native words have exactly the same gates at the same
positions, even before changing to the physical numbering. -/
theorem reflects {p q : Program W}
    (he : (circuit (physical p)).nativeWord = (circuit (physical q)).nativeWord) : p = q := by
  rw [ordered,ordered] at he
  exact List.map_injective_iff.mpr instruction_injective he

theorem ordered_prefix {q u v : Program W} (h : q = u ++ v) :
    (circuit (physical u)).nativeWord = (circuit (physical q)).nativeWord.take u.length := by
  rw [ordered,ordered,h,List.map_append]
  have hlen : u.length = (u.map instruction).length := by rw [List.length_map]
  rw [hlen,List.take_left]

end CoulombDynamics.Execution.Native
