module

public import CoulombDynamics.Uniform.Stream.Locate
public import CoulombDynamics.Uniform.Stream.ReturnPass

/-!
# Charging the exact arithmetic path of every return visit
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Navigation

open Execution Model Machine Stream.Cursor Clock

open Returns.Streaming
open Clock.Board

variable {n m g C L a : ℕ} {t : Overhead} {P : Parameters} {ε : ℝ}
    {D : Board n m g C L a t} {p : List (Packet C L a)}
    {gaps : List ℝ} {stamps : List Stamp} {hn : 1 ≤ n}

theorem range (N u w : ℕ) (h : Walk.cursorBits N u u ≤ w) :
    Walk.radix N u ^ (3*u+1+2) ≤ 2^(3*w) := by
  rw [Walk.radix,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [← show 3*(u+1) = 3*u+1+2 by omega,← Nat.mul_assoc,
    Nat.mul_comm (Walk.digitBits N u) 3,Nat.mul_assoc]
  exact Nat.mul_le_mul_left 3 h

def Accounted (D : Board n m g C L a t) (p : List (Packet C L a)) :=
  let w := 3 * Clock.memory t L
  let R := Walk.radix D.reference.cap D.reference.rate
  let price := Overhead.const (factor program)
  ∀ e ∈ D.log 0 p,
    ∃ u q v, p = u ++ q::v ∧
    let z := D.reference.carry 0 (u.map D.requestOf)
    ∃ i, i < 2^Clock.memory t L ∧
      let y := visit w R (D.row z q) i
      y.event = e ∧
      steps y + e.access + Meter.renderCost (paceBits t L) (payload e) + tickCost ≤
        charges price e ∧
      scratch w y ≤ (3*D.reference.rate+1+1)*(factor program*(w+1))

theorem per_row (hJ : 1 ≤ L) (h : D.Priced P gaps p) : Accounted D p := by
  unfold Accounted
  intro w R price e he
  obtain ⟨u,q,v,hu,i,hi,hq⟩ := lookup h.1 he
  refine ⟨u,q,v,hu,?_⟩
  intro z
  refine ⟨i,hi,?_⟩
  intro y
  have hr : 2 ≤ R := by
    have := Walk.radix_gt D.reference.cap D.reference.rate
    unfold R
    omega
  have hm : Walk.cursorBits D.reference.cap D.reference.rate D.reference.rate ≤
      Clock.memory t L := limit_fits (Returns.overhead t) (Clock.burst t) hJ
  have hb : (dispatch R (D.row z q) i).nodes ≤ 3*D.reference.rate+1 := by
    rw [show dispatch R (D.row z q) i = e from hq]
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (h.2.1 e he))
  have hz : i ≤ 2^w := hi.le.trans (Nat.pow_le_pow_right (by decide) (by unfold w; omega))
  have ho : Covers (3*D.reference.rate+1) w y e := by
    have hh := priced (visit_safe hr hb (range _ _ _ hm) hz) w
    rw [show dispatch R (D.row z q) i = e from hq] at hh
    exact hh
  exact ⟨ho.1,bill (b:=paceBits t L) (k:=tickCost) ho (payload e),ho.2.2⟩

theorem on_returns (hJ : 1 ≤ L) (h : D.Prepared hn P ε gaps stamps) :
    Accounted D (Stamp.packetsFrom C L a Stamp.zero stamps) :=
  per_row hJ h.1.1.1

end CoulombDynamics.Uniform.Navigation
