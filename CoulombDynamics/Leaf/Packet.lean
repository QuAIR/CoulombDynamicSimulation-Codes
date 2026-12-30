module

public import CoulombDynamics.Leaf.WalkHigh
public import CoulombDynamics.Leaf.WalkLow
public import CoulombDynamics.Leaf.DrawReject
public import CoulombDynamics.Leaf.Stages

/-!
# A shared register format for the three selectors

The direct path uses just the zeroth pair and transfer slot.
The higher-order selectors use the complete tape. Decoding and
immediately re-encoding returns the exact address in either case.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open Rates

structure Packet (m J q : ℕ) where
  order : Fin (binarySize q)
  pattern : Pattern (Position q) J q
  reel : Reel m

namespace Packet

set_option synthInstance.maxSize 2048

variable {m J q : ℕ} (z : FinalTime.Stage)

def blank (m J q : ℕ) : Token m J q := (((0,false),(0,false)),0,0,0,0,0,0)

def item (u : Tapes m J q q) (i : ℕ) : Token m J q :=
  if h : i < q then u ⟨i,h⟩ else blank m J q

def fromHigh (x : Paths m J q) : Packet m J q where
  order := x.1
  pattern :=
    { pair := fun i => (item x.2 i).1
      ctrl := fun i => (item x.2 i).2.1
      tag := fun i => (item x.2 i).2.2.1
      band := fun i => (item x.2 i).2.2.2.1
      dir := fun i => (item x.2 i).2.2.2.2.1 }
  reel i := (item x.2 i).2.2.2.2.2

def fromBare (J : ℕ) (x : BarePaths m q) : Packet m J q where
  order := 0
  pattern := ⟨fun _ => x.1 0,0,0,0,0⟩
  reel _ := x.2

def unpack : Inner z m J q → Packet m J q :=
  match z with
  | .bare => fromBare J
  | .rotation | .central => fromHigh

def view (P : Packet m J q) (r : Reel m) : Inner z m J q :=
  match z with
  | .bare => (fetch P.pattern.pair 0 1,r 0)
  | .rotation | .central => P.pattern.paths P.order r

theorem paths_high (x : Paths m J q) :
    (fromHigh x).pattern.paths (fromHigh x).order (fromHigh x).reel = x := by
  refine Prod.ext rfl ?_
  funext i
  change item x.2 (0+i.val) = x.2 i
  simp [item,i.isLt]

@[simp] theorem view_unpack (x : Inner z m J q) :
    view z (unpack z x) (unpack z x).reel = x := by
  cases z with
  | bare =>
    refine Prod.ext ?_ rfl
    funext i
    exact congrArg x.1 (Subsingleton.elim (0 : Fin 1) i)
  | rotation | central => exact paths_high x

variable {σ V : Type*} {n : ℕ} {pack : Label n σ → V} {t : Finset V}
  [Fintype σ] [DecidableEq σ] [DecidableEq V]

def run (P : Packet m J q) (L : Lookup (Position q) pack t)
    (s : ℕ) (p : Parameters) (S : Charges σ) (κ u : ℝ) : Walk m (Position q) :=
  let D := chosenScale (recordCount n σ) m J q
  match z with
  | .bare => Walk.direct L s p S κ u (fetch P.pattern.pair 0 1)
  | .rotation => P.pattern.rotation L s p S κ D u P.order
  | .central => P.pattern.central L s p S κ D u P.order

end Packet
end CoulombDynamics.Leaf
