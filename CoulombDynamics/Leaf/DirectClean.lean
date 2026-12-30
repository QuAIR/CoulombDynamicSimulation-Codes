module

public import CoulombDynamics.Leaf.DirectReport

/-!
# Clean simulation by the direct scan

The selected wires form a local checked query. The conjugated query
is reused at every sorted time. The individual estimate supplies a clean
operator bound on all valid electronic inputs.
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



namespace Direct

variable {H R : ℕ} {u δ : ℝ} {h : 0 < r.beta}

namespace Guide
variable (c : Guide z r n m q s R)

variable (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 32 ≤ q)
  (hi : Interval (z.span r h n m q) u δ)
  (ha : δ * Rates.rate z (r.records n) m q ≤ 1/2)
  {a : ℕ} {A : RawScheme (Port z r n m g q d s R) a}
set_option maxHeartbeats 800000

variable {Q L k : ℕ}

abbrev checked (A : RawScheme (Port z r n m g q d s R) a) :=
  A.protect.check s (direction z r n m g q d s R)

abbrev workspace (A : RawScheme (Port z r n m g q d s R) a) :=
  (c.Scratch g ⊕ (checked A).Aux) ⊕ Wires z n m q s r

def query (A : RawScheme (Port z r n m g q d s R) a) :=
  (c.stage g d).run (c.tap g d) (checked A).circuit

def circuit (A : RawScheme (Port z r n m g q d s R) a) (Q : ℕ)
    (hw : Query.width (Fintype.card (c.workspace A)) d Q ≤ k) :=
  Query.circuit (Query.addressed (c.query A)) Q hw

include hn hm hq hi ha in
theorem clean (c : Guide z r n m q (Q+q+8) R)
    (A : RawScheme (Port z r n m g q d (Q+q+8) R) a)
    (hA : Works h u δ A)
    (hL : speed z (r.records n) n m q b ≤ 2^L) (hb : Q+4+L ≤ d)
    (hw : Query.width (Fintype.card (c.workspace A)) d Q ≤ k) :
    Clean (legal n m g (Fin k)) (fun _ => True) (Code.compile (c.circuit A Q hw))
      (ordered (affine (FinalTime.generator (z.table r h n m g q)) u δ) 1)
      (unitError Q) := by
  have ht := (returns_family (g:=g) z r h (table n r) (roster n r) hn hm hq
    (by omega : 1*r.records n ≤ 8*r.records n) (w:=r.records n) le_rfl).retime hi ha
  rw [← generator (r:=r)]
  exact Query.staged_clean (n:=q) A (c.stage g d) (c.tap g d)
    (direction z r n m g q d (Q+q+8) R) hw (family hn hm hq hi ha g) hL hb
    (records n (recordCode m g)) (read z n m q (Q+q+8) r)
    _ (group_twice z m (bandsNeeded n m) q (r.records n)) ht
    (fun i x j a => c.reverse x i j a) (c.reports hn hm hq hi ha (by omega) hA)

end Guide
end Direct
end CoulombDynamics.Leaf
