module

public import CoulombDynamics.Partition.CellCost
public import CoulombDynamics.Partition.Head
public import CoulombDynamics.Partition.Equality

/-!
# The large-group stage at a split

The child calls operate directly on the data and the prepared cells.
Only these cells and the parallel head controls are added at this stage.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open Execution ColorWord Schedule
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000

variable {n m g N Q P S w W d warm : ℕ} {J V σ : Type} {ξ T r s : ℝ}
  (hQ : 4 ≤ Q) (p q : Procedure (Register N Q P S w m g))

def rounds :=
  Procedure.recovery (wake N P S w m g hQ false)
    (pulse N P S w m g hQ true false) (pulse N P S w m g hQ false true)
    (wake N P S w m g hQ true) p q

def nodeStage : Procedure (Array S w m g) :=
  ((Head.openAll N Q P S w m g).bracket (rounds hQ p q)).allocate

def nodeCost (N Q P w : ℕ) := 5 * cellCost N Q P + 2 * Head.cost w Q

variable {p q}

theorem nodeStage_idle (hp : p.Idle) (hq : q.Idle) : (nodeStage hQ p q).Idle := by
  apply Procedure.Idle.allocate
  apply Procedure.Idle.changeEq (i := inferInstanceAs (DecidableEq (Register N Q P S w m g)))
  apply Procedure.Idle.bracket Head.idle
  exact Procedure.recovery_idle (wake_budget hQ _ _ _ _ _ _ false).1
    (pulse_budget hQ _ _ _ _ _ _ true false).1 (pulse_budget hQ _ _ _ _ _ _ false true).1
    (wake_budget hQ _ _ _ _ _ _ true).1 hp hq

theorem nodeStage_fits {v x a b : ℕ} (hp : p.Fits v a) (hq : q.Fits x b) :
    (nodeStage hQ p q).Fits (S*nodeCost N Q P w + 2*v+x) (nodeCost N Q P w + 2*a+b) := by
  have ha := wake_budget hQ N P S w m g false
  have hb := pulse_budget hQ N P S w m g true false
  have hc := pulse_budget hQ N P S w m g false true
  have hd := wake_budget hQ N P S w m g true
  have hf := Procedure.recovery_fits ha.2.2 hb.2.2 hc.2.2 hd.2.2
    ha.2.1 hb.2.1 hc.2.1 hd.2.1 hp hq
  refine (Head.fits.bracket hf).changeEq.allocate.weaken ?_ ?_
  · change Fintype.card (Fin S × CellRow N Q P) + _ ≤ _
    rw [Fintype.card_prod,Fintype.card_fin,nodeCost,Nat.mul_add,
      Nat.mul_left_comm S 5,Nat.mul_left_comm S 2]
    have h := Nat.mul_le_mul_left S (cell_cost N Q P)
    omega
  unfold nodeCost
  omega

variable [Fintype J] [NeZero Q] {A : Layout N S J V} {D : System n m g N w σ V}

theorem Layout.Valid.nodeStage (ha : A.Valid D Q P W ξ T)
    (h : Geometry Q N d warm S W) (hs : ¬(warm = 0 ∧ S < Q ^ 3))
    (h₁ : 128 ≤ Q) (hN : 0 < N) (hP : 1 ≤ P)
    (hw : 2*N < 2^w) (hl : leafWidth Q < 2^w)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1 / 256) (hT : 0 ≤ T) (ht : T ≤ step Q)
    (hp : p.Acts (A.prepared D Q P) ((A.batch D Q P T).invoke (nextF Q warm S)) r)
    (hq : q.Acts (A.prepared D Q P) ((A.batch D Q P T).invoke (nextI Q warm S)) s) :
    (nodeStage hQ p q).Acts (A.embedding D) (A.largeTarget D Q T)
      (2*r+s+10*N*Real.exp (-(Q : ℝ)/4)) := by
  obtain ⟨hb,he⟩ := ha.joint_error h hs h₁ hN hP hξ hξ' hT ht
  have htgt := (ha.item_bounds hQ hP hξ hξ' hT ht).target_gram
  have hg := A.segments D hQ P T hb (Batch.pull_gram (A.jointChart D Q P T)
    (A.dataChart D Q P T) _ htgt)
  have hu := Procedure.recovery_acts hb hg.enter hg.toInverse hg.toLast hg.leave hp hq he
  exact ((A.open_moves D P hw hl).bracket hu).changeEq.allocate

end CoulombDynamics.Partition.Window
