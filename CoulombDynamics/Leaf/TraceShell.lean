module

public import CoulombDynamics.Leaf.SlotRule

/-!
# The arithmetic collision evaluator on every dyadic shell

The high-cutoff path chooses the narrow coordinates by an exact
comparison. The low-cutoff path uses the full cube and the zero kinetic
coefficient, so both paths share the same arithmetic.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model Slots

namespace Kick

variable {n m g r s : ℕ}

def shell (d : Kick n) (κ w B : ℝ) (narrow : Bool) (r : ℕ)
    (u : Config n m g → Lattice) (z : Lattice → Polar) (x : Config n m g)
    (i : Fin (capacity m)) :=
  d.slot κ w r (SlotMath.count narrow r B)
    (fun y => SlotMath.decode narrow r B (u y))
    (fun y => SlotMath.encode narrow r B (u y)) z x i

def solve (d : Kick n) (κ w B : ℝ) (filtering : Bool)
    (u : Config n m g → Lattice) (z : Lattice → Polar) (x : Config n m g)
    (i : TransferCoins m) : Answer (Config n m g) (TransferCoins m) :=
  let J := shellCount (2*m)
  let r : ℕ := 2^(i.1.val % J)
  let nw := filtering && decide (B < (r:ℝ)^2)
  let a := d.shell κ w B nw r u z x i.2
  ⟨a.data,(i.1,a.address),
    if fresh J (binarySize J) i.1.val then a.polar.times (gain (binarySize J) J)
    else Polar.scalar 0⟩

variable (d : Kick n) (p : Parameters) (c : Lattice → ℂ) (hc : ∀ v, ‖c v‖ ≤ weight p v)
  (κ w : ℝ) (hr : 0 < r) (hr' : r ≤ 2*m)
  (hm : 1 ≤ m) (hw : 1 ≤ w) (u : Config n m g → Lattice)
  (z : Lattice → Polar) (hz : ∀ v, (z v).Models s 1 (c v))

include hz in
theorem shell_filtered (hu : d.CoversWindow (r:=r) p κ w u)
    (x : Config n m g) (i : Fin (capacity m)) :
    (d.shell κ w ((p.side*w)^2) (decide ((p.side*w)^2 < (r:ℝ)^2)) r u z x i).Describes
      (d.windowShell p c hc κ w hr hr' hw u hu) s 1 x i := by
  let : NeZero (4*r) := ⟨by omega⟩
  let : NeZero (offsetCount r ((p.side*w)^2)) := ⟨Nat.succ_ne_zero _⟩
  simp only [windowShell]
  split
  next hb =>
    rw [decide_eq_true hb]
    apply d.slot_trace
    · exact fun y j => SlotMath.decode_narrow _ j
    · exact fun y v h => SlotMath.encode_narrow (hu y v h) hr hb
    · exact hz
  next hb =>
    rw [decide_eq_false hb]
    apply d.slot_trace
    · exact fun y j => SlotMath.decode_full j
    · exact fun y v h => SlotMath.encode_full h.2.2.1
    · exact hz

include hz in
theorem shell_bare (x : Config n m g) (i : Fin (capacity m)) :
    (d.shell 0 0 0 false r u z x i).Describes
      (d.bareShell p c hc hr hr') s 1 x i := by
  let : NeZero (4*r) := ⟨by omega⟩
  unfold bareShell Answer.Describes
  apply Scaled.Trace.cast
  exact d.slot_trace p c hc 0 0 hr _ _ _ _ _
    (fun y => SlotMath.decode false r 0 (u y)) (fun y => SlotMath.encode false r 0 (u y))
    (fun _ j => SlotMath.decode_full j) (fun _ _ h => SlotMath.encode_full h.2.2.1) z hz x i

include hz in
theorem solve_filtered (hu : ∀ r, d.CoversWindow (r:=r) p κ w u)
    (x : Config n m g) (i : TransferCoins m) :
    (d.solve κ w ((p.side*w)^2) true u z x i).Describes
      (d.filtered p c hc κ w hm hw u hu) s 1 x i := by
  let : NeZero (shellCount (2*m)) := ⟨(shellCount_pos _).ne'⟩
  unfold filtered Answer.Describes
  apply Scaled.Trace.cast
  simp only [solve,Bool.true_and]
  split
  next hf =>
    apply Scaled.Trace.binary _ _ _ hf
    apply d.shell_filtered
    exact hz
  next hf => exact Scaled.Trace.binary_unused _ _ _ _ _ _ hf _

include hz in
theorem solve_bare (x : Config n m g) (i : TransferCoins m) :
    (d.solve 0 0 0 false u z x i).Describes
      (d.bare p c hc hm) s 1 x i := by
  let : NeZero (shellCount (2*m)) := ⟨(shellCount_pos _).ne'⟩
  unfold bare Answer.Describes
  apply Scaled.Trace.cast
  simp only [solve,Bool.false_and]
  split
  next hf =>
    apply Scaled.Trace.binary _ _ _ hf
    apply d.shell_bare
    exact hz
  next hf => exact Scaled.Trace.binary_unused _ _ _ _ _ _ hf _

end Kick
end CoulombDynamics.Leaf
