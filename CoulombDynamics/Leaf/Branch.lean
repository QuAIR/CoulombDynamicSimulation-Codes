module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Loaded

/-!
# One legal branch of a physical path query

The catalog and roster are part of the semantic input, so the
same eventual circuit handles every represented roster. A branch
also fixes the clock, path and ticket registers.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Leaf.Formula
open CoulombDynamics.Partition CoulombDynamics.Leaf.Rates
set_option synthInstance.maxSize 2048

variable {n m g q b w d s : ℕ} {z : FinalTime.Stage} {p : Parameters} {T : ℝ}
  {r : ScalarSample p T b}


structure Branch (z : FinalTime.Stage) {p : Parameters} {T : ℝ} {b : ℕ}
    (r : ScalarSample p T b) (n m g q w d s : ℕ) where
  V : Type
  eqV : DecidableEq V
  count : ℕ
  den : ℕ
  catalog : Catalog (Label n r.Replica) V
  embedding : Fin count ↪ V
  config : Config n m g
  clock : Fin (2^d)
  ticket : Fin (2^s)
  path : Rates.Path z w n m q

namespace Branch
variable (B : Branch z r n m g q w d s) (h : 0 < r.beta) (u δ : ℝ)


instance : DecidableEq B.V := B.eqV

def request := Rates.request B.path
def focus := B.request.focus B.catalog B.embedding
def packet := Packet.unpack z B.path.2.2
def velocity := B.focus.velocity B.config
def time := B.clock.val * Grid.mesh 1 d

def walk :=
  (cacheWalk z r h B.catalog B.embedding B.request B.packet s B.den (u+δ*B.time)).scaled δ

def answer := deliver z r h B.catalog B.embedding s B.den u δ B.time B.config B.path

theorem answer_eq :
    B.answer h u δ =
      let a := B.walk h u δ B.velocity B.packet.reel
      ⟨a.data,B.request.address (B.packet.view z) a.address,a.polar⟩ := rfl

structure Moves (y : Config n m g) : Prop where
  respects : Respects B.catalog.pack ((B.request.selected B.count).map B.embedding) B.config y
  data : (B.answer h u δ).data = B.focus.velocity y

theorem solve (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 32 ≤ q)
    (hW : B.den * B.count ≤ 8*r.records n) (hw : B.count ≤ w) (hs : 8 ≤ s)
    (hi : Interval (z.span r h n m q) u δ) (ha : δ * Rates.rate z w m q ≤ 1/2) :
    ∃ y, B.Moves h u δ y ∧
      ((((family (g:=g) z r h B.catalog B.embedding hn hm hq hW hw).retime hi ha).select
        _ (unit_mesh_mem B.clock.isLt)).path.Estimate s q (B.config,B.path)
          (y,(B.answer h u δ).address) (B.answer h u δ).polar) := by
  obtain ⟨y,h₁,h₂,h₃⟩ := deliver_correct z r h B.catalog B.embedding hn hm hq hW hw hs
    hi ha (unit_mesh_mem B.clock.isLt) B.config B.path
  exact ⟨y,⟨h₁,h₂⟩,h₃⟩

abbrev Ports (D : Type) (z : FinalTime.Stage) (n m q w d s : ℕ) :=
  (D ⊕ Fin d) ⊕ Address z m (bandsNeeded n m) q s w

def wires {D : Type} (v : Bits D) (x : Rates.Path z w n m q) :
    Bits (Ports D z n m q w d s) :=
  Sum.elim (Sum.elim v (digits d B.clock.val))
    ((parse z m (bandsNeeded n m) q s w).symm (B.ticket,x))

def first {D : Type} (v : Bits D) := B.wires v B.path
def last {D : Type} (v : Bits D) := B.wires v (B.answer h u δ).address

end Branch
end CoulombDynamics.Leaf
