module

public import CoulombDynamics.Uniform.Stream.TaggedCost
public import CoulombDynamics.Uniform.Stream.TaggedBuilt
public import CoulombDynamics.Uniform.Rotation.Pack

/-!
# Source words on demand, with the original control flow

Each successful dispatch encodes one label as an opcode and two
integer pairs. Idle dispatches carry no number fields. The cursor,
the visits to empty subtrees and all per-event access counts are
independent of the conversion to source words.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics

open Execution CoulombDynamics.Uniform CoulombDynamics.Uniform.Rotation
open CoulombDynamics.Uniform.Stream.Cursor CoulombDynamics.Uniform.Walk

namespace Uniform.Marked

variable {W β : Type} {w n r d : ℕ} {p : Program W}
  (y : Walk n r d p) (x : Marked w y.code)

def sources : List (Source W) := (x.labelled y).tags.map encodeTag

def packets : Walk n r d (x.sources y) := (x.walk y).map encodeTag

def packetPort : Stream.Port (x.packets y).code := x.port.map encodeTag

theorem packet_decode : (x.packets y).code.map interpret = y.code :=
  Stream.decode_same x.decode encodeTag interpret interpret_pack

theorem packet_emit : (x.sources y).map interpret = p :=
  (x.packets y).erased_word y (x.packet_decode y)

theorem packet_length : (x.sources y).length = p.length :=
  (List.length_map (f:=interpret) (as:=x.sources y)).symm.trans
    (congrArg List.length (x.packet_emit y))

theorem packet_bounds : ∀ a ∈ x.sources y, Admitted w a :=
  (pack_list (x.labelled y).tags).2

theorem packet_events : (x.packets y).events.map (Dispatch.map interpret) = y.events :=
  (x.packets y).erased_events y (x.packet_decode y)

theorem packet_ask (B : ℕ) (rev : Bool) (z : ℕ) :
    ((x.packetPort y).ask B rev z).map interpret =
      dispatch B (if rev then y.code.reverse else y.code) z :=
  (x.packetPort y).project (x.packet_decode y) B z rev

theorem packet_price (B : ℕ) (rev : Bool) (z : ℕ) :
    ∀ a ∈ ((x.packetPort y).ask B rev z).out, Admitted w a := by
  intro a ha
  change (x.port.ask B rev z).out.map encodeTag = some a at ha
  obtain ⟨i,_,rfl⟩ := Option.map_eq_some_iff.mp ha
  exact pack_admitted i

theorem packet_relay (receive : β → Dispatch (Source W) → β) (u : β) :
    (x.packetPort y).relay (radix n r) receive (fuel n r) u =
      ((x.packets y).events.foldl receive u,0) :=
  Stream.Port.relay_full (x.packets y) _ _ _

theorem packet_consume (consume : β → Gate W → β) (u : β) :
    (x.packetPort y).run (radix n r) (fun v a => consume v (interpret a)) (fuel n r) u =
      (p.foldl consume u,0) := by
  rw [(Stream.Port.controller (x.packets y) (x.packetPort y) _ _).1,
    ← List.foldl_map,x.packet_emit y]

theorem packet_pointwise [Fintype W] [DecidableEq W] (b : ℕ) :
    Execution.Pointwise (Frame.unitError b) p (run ((x.sources y).map (generate b))) := by
  rw [run_map]
  have h := finite_pointwise (x.packet_bounds y) b
  rw [x.packet_emit y] at h
  exact h

theorem packet_load (y : Walk n r r p) (x : Marked w y.code) :
    (x.packets y).load = y.load :=
  (x.packets y).erased_load y (x.packet_decode y)

theorem packet_account {bits : ℕ} {work : ℝ} (y : Walk n r r p) (x : Marked w y.code)
    (h : y.Account bits work) : (x.packets y).Account bits work :=
  (x.packets y).account_erased y (x.packet_decode y) h

end Uniform.Marked

namespace Execution.MarkedBuilt

open Model

variable {n m g w d l r : ℕ} {G ε : ℝ} {A : Op n m g}
    {S : (Config n m g → ℂ) → Prop} (x : MarkedBuilt S A ε w G d l r)

def sources := x.marked.sources x.base.walk

def packets : Walk l r r x.sources := x.marked.packets x.base.walk

def packetPort : Uniform.Stream.Port x.packets.code := x.marked.packetPort x.base.walk

theorem packet_decode : x.packets.code.map interpret = x.base.walk.code :=
  x.marked.packet_decode x.base.walk

theorem packet_emit : x.sources.map interpret = x.base.p := x.marked.packet_emit x.base.walk

theorem packet_bounds : ∀ a ∈ x.sources, Admitted r a := x.marked.packet_bounds x.base.walk

theorem packet_events : x.packets.events.map (Dispatch.map interpret) = x.base.walk.events :=
  x.marked.packet_events x.base.walk

theorem packet_load : x.packets.load = x.base.walk.load := x.marked.packet_load x.base.walk

theorem packet_price (B : ℕ) (rev : Bool) (z : ℕ) :
    ∀ a ∈ (x.packetPort.ask B rev z).out, Admitted r a := x.marked.packet_price x.base.walk B rev z

theorem packet_pointwise (b : ℕ) :
    Execution.Pointwise (Frame.unitError b) x.base.p (run (x.sources.map (generate b))) :=
  x.marked.packet_pointwise x.base.walk b

end Execution.MarkedBuilt
end CoulombDynamics
