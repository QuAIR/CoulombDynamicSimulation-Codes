module

public import CoulombDynamics.Partition.AddressedSolver
public import CoulombDynamics.Partition.CatalogClock
public import CoulombDynamics.Leaf.Factory

/-!
# Feeding a concrete leaf factory into the numerical printer

The table and the generated program are explicit functions of the same
window result. No choice of a gate list is needed to assemble a driver.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Leaf.WindowResult

open Execution CoulombDynamics.Frame Model CoulombDynamics.Partition
open CoulombDynamics.Partition.Window CoulombDynamics.Partition.ColorWord
open CoulombDynamics.Uniform
open scoped Matrix.Norms.L2Operator Classical
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 700000

variable {p : Parameters} {T : ℝ} {P : Overhead}
  {n m g q b Q H w N : ℕ} {z : FinalTime.Stage} {r : ScalarSample p T b}
  {h : 0 < r.beta} {hx : 0 < leafWidth Q} {u δ : Uniform.Fraction}
  (a : WindowResult P n m g q Q H (leafWidth Q) w z r h hx u δ)

theorem silent : Sends (Code.compile a.code) 0 0 := by
  have hzero := a.off 0 (by simp)
  have hz : Sum.elim (0 : Bits (LeafBus Q w m g)) (0 : Bits (Fin (P H))) = 0 := by
    funext i
    cases i <;> rfl
  rw [hz] at hzero
  exact hzero

def driver (room : Window.Dispatch.Costs.Room N Q (q+1) w H) (hm : m ≤ 2^H) (hg : g ≤ 2^H) :
    Driver P N Q (q+1) H m g w where
  room := room
  modes := hm
  grid := hg
  positive := Nat.succ_pos _
  table := Code.compile a.code
  length := (Code.length_compile _).le.trans a.length
  silent := Instances.sends a.silent

theorem driver_printable (room : Window.Dispatch.Costs.Room N Q (q+1) w H)
    (hm : m ≤ 2^H) (hg : g ≤ 2^H) :
    Program.Printable (P H) (a.driver room hm hg).table :=
  a.printable.compile

theorem ready (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 1 ≤ q)
    {V : Type} [inst : DecidableEq V]
    (C : Catalog (Label n r.Replica) V) (idx : V ↪ Fin (2*N)) (blank : Record m g)
    {G₀ : Table V (Config n m g)} (hs : Smooth G₀)
    (hs' : Recorded (fun i => C.pack (.inl i)) G₀) {speed τ ξ : ℝ}
    (hN : N ≤ 4*r.records n) (hww : 2*N < 2^w)
    (he : ∀ s t, G₀ s t =
      speed • cluster C.pack s.val (z.table r h n m g q) (u.value + speed*t))
    (hδ : speed * τ = δ.value) :
    Ready (systemOf C idx (Source.src r w) blank hs hs') Q (q+1) ξ τ
      (Real.exp (-(Q:ℝ)/4)) (Code.compile a.code) := by
  have hdv : inst = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst inst
  refine ⟨a.silent,?_⟩
  intro d hv hsmall
  have ht₁ := (hv.fits.trans (d.slots_le N)).trans_lt hww
  have ht₂ := hv.den.trans_lt (show N < 2^w by omega)
  have ht₃ := hv.slot_count.trans (show 2*N ≤ 8*r.records n by omega)
  have huse := a.clean C d.e (fun v => (idx v).val) hv.fits (d.small hsmall).le ht₁ ht₂ ht₃
    (fun _ => blank)
  have hempty := C.empty (z.dense r h g hn hm hq)
  rw [target_affine C idx (Source.src r w) blank hs hs' d hempty he hδ]
  exact (huse.operator (unitError_pos Q).le).trans (unit_error_exp Q)

end CoulombDynamics.Leaf.WindowResult
