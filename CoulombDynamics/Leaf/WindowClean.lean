module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.WindowReport
public import CoulombDynamics.Leaf.ReportClean

/-!
# Recovery on a nonempty interval

The recovered operation leaves the stamp, address and all
transient networks clean to precision 2 to the negative Q on
the encoded subspace.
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


namespace WindowSpec

variable {V : Type} [DecidableEq V] {W slots den R a : ℕ} {u δ : ℝ}
  (C : Catalog (Label n r.Replica) V) (e : Fin W ↪ V)

set_option maxHeartbeats 800000
variable {h : 0 < r.beta}
  (index : V → ℕ) (hslots : W ≤ slots) (hS : slots ≤ w)
  (hp : 0 < slots) (hr : W < 2^R) (hd : den < 2^R)
  (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 32 ≤ q) (hW : den*W ≤ 8*r.records n)
  (hs : 8 ≤ s) (hi : Interval (z.span r h n m q) u δ)
  (ha : δ * Rates.rate z w m q ≤ 1/2)
  (outside : Rest C e m g) {A : RawScheme (Branch.WindowData.Port z n m g q w d s R) a}

variable {Q L k : ℕ}

abbrev direction (z : FinalTime.Stage) (n m g q w d s R : ℕ) :=
  fullMask z m (bandsNeeded n m) q s w (Window.Array w R m g ⊕ Fin d)

abbrev checked (A : RawScheme (Branch.WindowData.Port z n m g q w d s R) a) :=
  A.protect.check s (direction z n m g q w d s R)

abbrev workspace (A : RawScheme (Branch.WindowData.Port z n m g q w d s R) a) :=
  (checked A).Aux ⊕ Address z m (bandsNeeded n m) q s w

def recovered (A : RawScheme (Branch.WindowData.Port z n m g q w d s R) a)
    (Q : ℕ) (hw : Query.width (Fintype.card (workspace A)) d Q ≤ k) :=
  Query.circuit (Query.addressed (checked A).circuit) Q hw

include hp hr hd hn hm hq hW hi ha in
theorem recover
    (A : RawScheme (Branch.WindowData.Port z n m g q w d (Q+q+8) R) a)
    (hA : Branch.WindowData.Works h u δ A)
    (hL : speed z w n m q b ≤ 2^L) (hb : Q+4+L ≤ d)
    (hw : Query.width (Fintype.card (workspace A)) d Q ≤ k) :
    Clean ((code C e index hslots hS den R m g).trans (pad _ (Fin k)))
      (fun _ => True) (Code.compile (recovered A Q hw))
      (ordered (affine (generator C e den (z.table r h n m g q) outside) u δ) 1)
      (unitError Q) := by
  have ht := ((returns_family z r h C e hn hm hq hW
    (hslots.trans hS)).retime hi ha).slice (split C e m g) outside
  exact Query.report_clean (n:=q) A (direction z n m g q w d (Q+q+8) R) hw
    (localFamily C e hslots hS hn hm hq hW hi ha outside) hL hb
    (code C e index hslots hS den R m g) (parse z m (bandsNeeded n m) q (Q+q+8) w)
    _ (group_twice z m (bandsNeeded n m) q w) ht
    (fun _ x j v => pack_mask _ _ _ _ _ _ _ x j v)
    (reports C e index hslots hS hp hr hd hn hm hq hW (by omega) hi ha outside hA)

end WindowSpec
end CoulombDynamics.Leaf
