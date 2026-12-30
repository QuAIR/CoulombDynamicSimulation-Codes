module

public import CoulombDynamics.Uniform.Stream.ClockRotor
public import CoulombDynamics.Uniform.Stream.StackPort

/-!
# The integer interface of a labelled streaming clock

A board contains a finite laboratory provider and one integer
prefactor. Inputs are signed pairs. Both interaction-picture rotations
are computed from this pair and the previous accumulator alone.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model Workspace Returns Returns.Streaming Stream.Cursor
open CoulombDynamics.Frame (DyadicSample physicalPrefactor)

structure Device (I W : Type) (m L a c w : ℕ) where
  hm : 1 ≤ m
  room : 4*Free.axisCost m + (4*L+25) ≤ c
  size : a ≤ L
  mode : Picture
  code : ℤ
  provider : Family I W w

abbrev Board (n m g C L a : ℕ) (r : Overhead) :=
  Device (Key C L) (Register n m g (r L)) m L a (charge r L) (r L)

namespace Board

variable {n m g C L a : ℕ} {P : Parameters} {r : Overhead}
  (B : Board n m g C L a r)

abbrev W (n m g L : ℕ) (r : Overhead) := Register n m g (r L)
abbrev Label (n m g L : ℕ) (r : Overhead) := Tagged (W n m g L r) (charge r L)
abbrev Report (n m g L : ℕ) (r : Overhead) := Dispatch (Option (Label n m g L r))

def reference := driver n g B.hm L a r B.code B.mode

def requestOf (q : Packet C L a) : Request (W n m g L r) :=
  requestAt B.provider.base (q.decode B.size)

def clock (z : ℕ) (q : Packet C L a) : Reg → ℕ :=
  run L (L+7) a z (q.decode B.size).1

def counts (z : ℕ) (q : Packet C L a) :=
  let u := magnitudes (L+7) (B.clock z q) B.code
  (min (u .gap) (2^(4*L+24)),min (u .half) (2^(4*L+24)))

def output (z : ℕ) (q : Packet C L a) : Stream (Gate (W n m g L r)) :=
  let body := B.provider.base (q.decode B.size).2
  match B.mode with
  | .laboratory => body
  | .interaction =>
    let u := B.counts z q
    ((rotation n g (r L) (L+7) B.hm (-(u.1:ℤ))).code.append body).append
      (rotation n g (r L) (L+7) B.hm u.2).code

def tagged (z : ℕ) (q : Packet C L a) : Marked (charge r L) (B.output z q) := by
  have hc : r L ≤ charge r L := by rw [charge_eq,overhead_apply]; omega
  let x := (B.provider.mark (q.decode B.size).2).mono hc
  rw [output]
  dsimp only
  split
  · exact x
  let u := B.counts z q
  let y := markedRotation n g (r L) B.hm (L:=L) (-(u.1:ℤ))
    (by rw [Int.natAbs_neg,Int.natAbs_natCast]; exact min_le_right _ _)
  let t := markedRotation n g (r L) B.hm (L:=L) (u.2:ℤ)
    (by rw [Int.natAbs_natCast]; exact min_le_right _ _)
  exact (((y.mono B.room).append x).append (t.mono B.room))

def row (z : ℕ) (q : Packet C L a) :=
  ((B.tagged z q).code.map some).append (.leaf [none])

def port (z : ℕ) (q : Packet C L a) : Stream.Port (B.row z q) :=
  ((B.tagged z q).port.map some).append (.leaf [none])

set_option maxHeartbeats 1000000 in
theorem output_eq {z : ℕ} {q : Packet C L a} (f : DyadicSample (L+7) (physicalPrefactor P))
    (hf : B.code = f.code) (hz : z ≤ 2^clockWidth L (L+7) a)
    (hy : (B.requestOf q).1 ≤ 2^clockWidth L (L+7) a) :
    B.output z q = B.reference.render (B.reference.reading z (B.requestOf q)) (B.requestOf q).2 := by
  have h := magnitudes_le hz hy f
  change B.output z q =
    render n g (r L) (L+7) B.hm B.code B.mode (B.clock z q) (B.provider.base (q.decode B.size).2)
  change magnitudes (L+7) (B.clock z q) f.code .gap ≤ 2^(4*L+24) ∧
    magnitudes (L+7) (B.clock z q) f.code .half ≤ 2^(4*L+24) at h
  unfold output render
  cases B.mode
  · rfl
  simp only [counts]
  rw [hf,min_eq_left h.1,min_eq_left h.2]

theorem row_eq {z : ℕ} {q : Packet C L a} (f : DyadicSample (L+7) (physicalPrefactor P))
    (hf : B.code = f.code) (hz : z ≤ 2^clockWidth L (L+7) a)
    (hy : (B.requestOf q).1 ≤ 2^clockWidth L (L+7) a) :
    (B.row z q).map (Option.map Tagged.gate) = B.reference.row z (B.requestOf q) := by
  have he : ((B.tagged z q).code.map some).map (Option.map Tagged.gate) =
      (B.output z q).map some := by
    refine Eq.trans ?_ (congrArg (Stream.map some) (B.tagged z q).decode)
    rw [Stream.map_compose,Stream.map_compose]
    rfl
  change (((B.tagged z q).code.map some).map (Option.map Tagged.gate)).append
    (.leaf [none]) = _
  rw [he,B.output_eq f hf hz hy]
  rfl

end Board
end CoulombDynamics.Uniform.Clock
