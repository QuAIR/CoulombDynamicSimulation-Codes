module

public import CoulombDynamics.Uniform.Stream.Absolute

/-!
# Streaming absolute readings through the finite controller

Two bounded integer ticks form a packet at the next cut. Only the previous
stamp survives between cuts in addition to the board state. The packet list
in the specification is unnecessary in the fused implementation.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model FinalTime.Builder Returns Returns.Streaming Stream.Cursor
open Rotation (Entry)
open Workspace.Free (axisCost)

variable {n m g C L a K : ℕ} {P : Parameters} {r : Overhead}
    {T ε : ℝ} {gaps : List ℝ} {β : Type} {u : List Stamp}

namespace Stamp

/-- A common exponent for the magnitudes at the two input precisions. -/
def exponent (C L : ℕ) := 5*L+C+15

theorem magnitudes {x : Stamp} (ha : a ≤ L) (hx : Sized C L a x) :
    x.low.natAbs ≤ 2^exponent C L ∧ x.high.natAbs ≤ 2^exponent C L :=
  ⟨hx.1.trans (Nat.pow_le_pow_right (by decide) (by unfold exponent; omega)),
    hx.2.trans (Nat.pow_le_pow_right (by decide) (by unfold exponent fine; omega))⟩

def subtract (C L : ℕ) (x y : ℤ) : ℤ :=
  StampMachine.read (Machine.tick StampMachine.program
    (Machine.width StampMachine.program (exponent C L)) (StampMachine.input x y))

def packet (C L a : ℕ) (x y : Stamp) : Packet C L a :=
  clampPacket C L a (subtract C L x.low y.low) (subtract C L x.high y.high)

theorem packet_eq {x y : Stamp} (ha : a ≤ L) (hx : Sized C L a x) (hy : Sized C L a y) :
    packet C L a x y = difference C L a x y := by
  obtain ⟨xl,xh⟩ := magnitudes ha hx
  obtain ⟨yl,yh⟩ := magnitudes ha hy
  simp only [packet,subtract,difference,(StampMachine.execute xl yl).1,(StampMachine.execute xh yh).1]

/-- Reference output of the two ticks, before fusing the consumer. -/
def compiled (C L a : ℕ) (x : Stamp) : List Stamp → List (Packet C L a)
  | [] => []
  | y::ys => packet C L a x y :: compiled C L a y ys

theorem compiled_eq {x : Stamp} (ha : a ≤ L) (hx : Sized C L a x)
    (hu : ∀ y ∈ u, Sized C L a y) :
    compiled C L a x u = packetsFrom C L a x u := by
  induction u generalizing x with
  | nil => rfl
  | cons y ys ih =>
    have hy := hu y List.mem_cons_self
    rw [compiled,packetsFrom,packet_eq ha hx hy,ih hy (fun z hz => hu z (List.mem_cons_of_mem y hz))]

/-- The old reading is overwritten as soon as its packet has been consumed. -/
def push (C L a : ℕ) (step : β → Packet C L a → β) (z : Stamp × β) (y : Stamp) :
    Stamp × β := (y,step z.2 (packet C L a z.1 y))

theorem fused (C L a : ℕ) (step : β → Packet C L a → β) (x : Stamp) (z : β)
    (u : List Stamp) :
    (u.foldl (push C L a step) (x,z)).2 = (compiled C L a x u).foldl step z := by
  induction u generalizing x z with
  | nil => rfl
  | cons y ys ih =>
    rw [List.foldl_cons,compiled,List.foldl_cons]
    exact ih y (step z (packet C L a x y))

/-- The two port reads are already charged by the board. Add the ticks,
two magnitude tests and a selection for the packet guard. -/
def ticks := 2 * Machine.instructions StampMachine.program 1 + 3

def allowance := 2 * StampMachine.operations + 3

theorem ticks_le : ticks ≤ allowance := by
  have h : Machine.instructions StampMachine.program 1 ≤ StampMachine.operations := by
    simpa only [Nat.mul_one, StampMachine.operations] using
      (Machine.costs StampMachine.program 1 0).1
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) _

/-- Two banks, both signed pairs with one sign bit each per field, and
three guard bits. A magnitude equal to the bound uses exponent + 1 bits. -/
def buffers (C L : ℕ) :=
  2 * Machine.storage StampMachine.program (exponent C L) + 4 * (exponent C L+2) + 3

end Stamp

def stampedFee (r : Overhead) := paceFee r + Overhead.const Stamp.allowance

def stampedSpace (r : Overhead) (C : ℕ) : Overhead :=
  let w : Overhead := 5*Overhead.input+Overhead.const C+15
  storage r (portFee r) C + (2*(Overhead.const StampMachine.operations*(w+1))+4*(w+2)+3)

theorem stamped_space (r : Overhead) (C L : ℕ) :
    storage r (portFee r) C L + Stamp.buffers C L ≤ stampedSpace r C L := by
  have h := (Machine.costs StampMachine.program 1 (Stamp.exponent C L)).2
  exact Nat.add_le_add le_rfl (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h)
    le_rfl) le_rfl)

/-- Include the actual clock widths and the rendering bank in the same bound. -/
theorem stamped_sizes (r : Overhead) (C : ℕ) (hl : 1 ≤ L) (ha : a ≤ L) :
    let N := limit (overhead r) L
    let v := burst r L
    let k := base r L
    let j := extra r L
    let b := Walk.cursorBits N v v
    b+(k+j+1)+(k+j+j)+(L+1)+space (clockWidth L (L+7) a)+Machine.storage clamp (keyBits C L)
      + Rotation.Interpreter.Bank.footprint (Rotation.Interpreter.precision (portFee r)) (charge r) L
      + Stamp.buffers C L ≤ stampedSpace r C L :=
  le_trans (Nat.add_le_add (Nat.add_le_add (port_sizes r C hl ha) le_rfl) le_rfl)
    (stamped_space r C L)

namespace Board

variable (B : Board n m g C L a r) (hn : 1 ≤ n) (b : ℕ)

/-- No intermediate list of delay packets or of controller visits. -/
def stampedIssue (receive : β → Entry (W n m g L r) b → β) (z : β) (u : List Stamp) : β :=
  (u.foldl (Stamp.push C L a (B.next (fun v e => receive v (B.issueOne hn b e))))
    (Stamp.zero,0,z)).2.2

theorem stampedIssue_eq (hu : ∀ x ∈ u, Stamp.Sized C L a x) (i : ℕ)
    (receive : β → Entry (W n m g L r) b → β) (z : β) :
    B.stampedIssue hn b receive z (u.take i) =
      B.pacedIssue hn b receive z ((Stamp.packetsFrom C L a Stamp.zero u).take i) := by
  have hz : Stamp.Sized C L a Stamp.zero := by simp [Stamp.Sized, Stamp.zero]
  have hu' : ∀ x ∈ u.take i, Stamp.Sized C L a x :=
    fun x hx => hu x (List.mem_of_mem_take hx)
  rw [stampedIssue,Stamp.fused,Stamp.compiled_eq B.size hz hu',Stamp.take]
  rfl

def stampedCost (u : List Stamp) :=
  B.pacedCost (Stamp.compiled C L a Stamp.zero u) + u.length * Stamp.ticks

theorem stamped_total (ht : 0 ≤ gaps.sum) (hl : u.length = gaps.length)
    (hu : ∀ x ∈ u, Stamp.Sized C L a x)
    (hf : B.Finished hn P ε gaps (Stamp.packetsFrom C L a Stamp.zero u)) :
    (B.stampedCost u : ℝ) ≤ returnBound (stampedFee r L) n m gaps.length P gaps.sum := by
  have hz : Stamp.Sized C L a Stamp.zero := by simp [Stamp.Sized, Stamp.zero]
  have hp := rate_nonneg n m P
  have h₁ : (gaps.length:ℝ) ≤ n*((gaps.length:ℝ)+gaps.sum * rate n m P) :=
    (le_add_of_nonneg_right (mul_nonneg ht hp)).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn))
  have h₂ : (Stamp.ticks:ℝ) ≤ Stamp.allowance := by exact_mod_cast Stamp.ticks_le
  rw [stampedCost,Stamp.compiled_eq B.size hz hu,hl,Nat.cast_add,Nat.cast_mul]
  refine (add_le_add hf.2.1 (mul_le_mul h₁ h₂ (by positivity) (by positivity))).trans_eq ?_
  rw [show stampedFee r L = paceFee r L + Stamp.allowance from rfl]
  unfold returnBound
  push_cast
  ring

def Stamped (P : Parameters) (ε : ℝ) (gaps : List ℝ) (u : List Stamp) : Prop :=
  let p := Stamp.packetsFrom C L a Stamp.zero u
  B.Finished hn P ε gaps p ∧
  Stamp.compiled C L a Stamp.zero u = p ∧
  (∀ i, ∀ {β : Type} (receive : β → Entry (W n m g L r) (paceBits r L) → β) (z : β),
    B.stampedIssue hn (paceBits r L) receive z (u.take i) =
      B.pacedIssue hn (paceBits r L) receive z (p.take i)) ∧
  (B.stampedCost u:ℝ) ≤ returnBound (stampedFee r L) n m gaps.length P gaps.sum ∧
  storage r (portFee r) C L + Stamp.buffers C L ≤ stampedSpace r C L

end Board

/-- Keep the provider and both pictures of the original absolute readout.
All prefix equalities hold for arbitrary consumers of the finite entries. -/
theorem AbsoluteReadout.stamped {hi : FinalTime.Instance P n m C T ε}
    {s : Supply P T} {F : MarkedProvider n m g C L r} (h : AbsoluteReadout hi K s F) :
    let a := Nat.clog 2 K
    ∃ (room : 4*axisCost m + (4*L+25) ≤ charge r L) (size : a ≤ L),
    ∀ gaps : List ℝ, gaps.sum = T → gaps.length = K → (∀ t ∈ gaps, 0 < t) →
    ∀ u, Stamp.Names C L a 0 gaps u →
      (∀ x ∈ u, Stamp.Sized C L a x) ∧ ∀ mode : Picture,
      let f := (s.sample (L+7)).prefactor
      let B : Board n m g C L a r := ⟨hi.cutoff,room,size,mode,f.code,F⟩
      B.Stamped hi.electrons P ε gaps u := by
  obtain ⟨room,size,ready⟩ := h
  intro a
  refine ⟨room,size,?_⟩
  intro gaps hs hl hp u hu
  obtain ⟨hsz,hf⟩ := ready gaps hs hl hp u hu
  refine ⟨hsz,?_⟩
  intro mode f B
  have hz : Stamp.Sized C L a Stamp.zero := by simp [Stamp.Sized, Stamp.zero]
  exact ⟨hf mode,Stamp.compiled_eq size hz hsz,
    fun i {_} receive z => B.stampedIssue_eq hi.electrons _ hsz i receive z,
    B.stamped_total hi.electrons (by rw [hs]; exact hi.time) (Stamp.names_length hu) hsz (hf mode),
    stamped_space r C L⟩

end CoulombDynamics.Uniform.Clock
