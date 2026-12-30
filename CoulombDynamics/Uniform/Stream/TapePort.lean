module

public import CoulombDynamics.Uniform.Stream.IntegerRender
public import CoulombDynamics.Uniform.Stream.Packets
public import CoulombDynamics.Uniform.Rotation.Stream

/-!
# Executing the integer renderer directly at the labelled port

The emitted finite tape and the logical program are synchronized at
every request. The interpreter is invoked only on a successful fetch,
with a total charge for both arithmetic stacks across all fetches.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Marked

open Execution Rotation Rotation.Interpreter Stream.Cursor Walk

variable {W β : Type} {w n r d : ℕ} {p : Program W}
  (y : Walk n r d p) (x : Marked w y.code) (b : ℕ)

def tape : List (Entry W b) := (x.sources y).map (render b)

def tapeWalk : Walk n r d (x.tape y b) := (x.packets y).map (render b)

def tapePort : Stream.Port (x.tapeWalk y b).code := (x.packetPort y).map (render b)

theorem tape_eq : x.tape y b = (x.sources y).map (generate b) := by
  simp only [tape,show render (W:=W) b = generate b from funext (render_eq b)]

theorem tape_output (consume : β → Entry W b → β) (u : β) :
    (x.tapePort y b).run (radix n r) consume (fuel n r) u =
      ((x.tape y b).foldl consume u,0) :=
  (Stream.Port.controller (x.tapeWalk y b) _ consume u).1

theorem tape_event (B : ℕ) (rev : Bool) (z : ℕ) :
    (x.tapePort y b).ask B rev z =
      ((x.packetPort y).ask B rev z).map (render b) := rfl

theorem tape_access (B : ℕ) (rev : Bool) (z : ℕ) :
    let a := (x.tapePort y b).ask B rev z
    let g := dispatch B (if rev then y.code.reverse else y.code) z
    a.bank = g.bank ∧ a.access = g.access ∧ a.out.isSome = g.out.isSome := by
  rw [← x.packet_ask y B rev z,tape_event]
  simp [Dispatch.map,Dispatch.access]

theorem tape_work (B : ℕ) (rev : Bool) (z : ℕ) :
    (∀ s ∈ ((x.packetPort y).ask B rev z).out, safeEntry b w s) ∧
    ((x.sources y).map (visits b)).sum ≤ p.length * (2*Script.budget b (4*w+8)) := by
  refine ⟨fun s hs => safe (x.packet_price y B rev z s hs) b,?_⟩
  exact (visits_sum (x.packet_bounds y) b).trans_eq (by rw [x.packet_length y])

theorem tape_physical [Fintype W] [DecidableEq W] :
    Execution.Pointwise (Frame.unitError b) p (Rotation.run (x.tape y b)) := by
  rw [x.tape_eq y b]
  exact x.packet_pointwise y b

theorem tape_account {bits : ℕ} {work : ℝ} (y : Walk n r r p) (x : Marked w y.code)
    (h : y.Account bits work) (b : ℕ) :
    (x.tapeWalk y b).Account bits work :=
  (Walk.account_iff (x:=x.packets y) (y:=x.tapeWalk y b) (g:=render b) rfl).mp
    (x.packet_account y h)

theorem synchronized {bits : ℕ} {work : ℝ} (y : Walk n r r p) (x : Marked w y.code)
    (h : y.Account bits work) :
    Synchronized p (x.sources y) n r bits work := by
  have h₁ := x.packet_account y h
  refine ⟨x.packets y,y,x.packet_decode y,h₁,h,fun b => ⟨?_,?_⟩⟩
  · exact (Walk.account_iff (x:=x.packets y) (y:=(x.packets y).map (finiteGate b))
      (g:=finiteGate b) rfl).mp h₁
  intro z
  rw [dispatch_map,Dispatch.bank_map]
  have hz := congrArg Dispatch.bank (x.packet_ask y (radix n r) false z)
  rw [Dispatch.bank_map,Stream.Port.correct] at hz
  exact hz

end CoulombDynamics.Uniform.Marked

namespace CoulombDynamics.Execution.MarkedBuilt

open Model CoulombDynamics.Uniform CoulombDynamics.Uniform.Rotation
open CoulombDynamics.Uniform.Rotation.Interpreter CoulombDynamics.Uniform.Walk

variable {n m g w d l r bits : ℕ} {G ε work : ℝ} {A : Op n m g}
    {S : (Config n m g → ℂ) → Prop} (x : MarkedBuilt S A ε w G d l r) (b : ℕ)

def tape := x.marked.tape x.base.walk b

def tapeWalk : Walk l r r (x.tape b) := x.marked.tapeWalk x.base.walk b

def tapePort : Uniform.Stream.Port (x.tapeWalk b).code := x.marked.tapePort x.base.walk b

theorem tape_eq : x.tape b = x.sources.map (generate b) := x.marked.tape_eq x.base.walk b

theorem tape_physical : Pointwise (Frame.unitError b) x.base.p (Rotation.run (x.tape b)) :=
  x.marked.tape_physical x.base.walk b

theorem tape_output {β : Type}
    (consume : β → Entry (Wires n (RecordWires m g) (Fin w)) b → β) (u : β) :
    (x.tapePort b).run (radix l r) consume (fuel l r) u = ((x.tape b).foldl consume u,0) :=
  x.marked.tape_output x.base.walk b consume u

theorem tape_account (h : x.base.walk.Account bits work) :
    (x.tapeWalk b).Account bits work := x.marked.tape_account x.base.walk h b

theorem synchronized (h : x.base.walk.Account bits work) :
    Synchronized x.base.p x.sources l r bits work := x.marked.synchronized x.base.walk h

theorem tape_work (h : x.base.walk.Account bits work) :
    ((x.tapeWalk b).load:ℝ) + ((x.sources.map (visits b)).sum:ℝ) ≤
      work + G * (2*Script.budget b (4*r+8):ℕ) := by
  refine add_le_add (x.tape_account b h).combined ?_
  have hx : (x.sources.map (visits b)).sum ≤ x.base.p.length * (2*Script.budget b (4*r+8)) :=
    (x.marked.tape_work x.base.walk b 1 false 1).2
  exact (show _ ≤ (x.base.p.length:ℝ) * (2*Script.budget b (4*r+8):ℕ) by exact_mod_cast hx).trans
    (mul_le_mul_of_nonneg_right x.base.length (by positivity))

end CoulombDynamics.Execution.MarkedBuilt
