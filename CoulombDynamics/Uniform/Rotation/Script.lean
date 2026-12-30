module

public import CoulombDynamics.Uniform.Rotation.Shift
public import CoulombDynamics.Uniform.Formula.Stack

/-!
# Integer-only generation of the two fields of a rotation
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Rotation

open Execution Model Matrix CoulombDynamics.Partition

open Formula CoulombDynamics.Frame

structure Script where
  mass : Formula
  angle : Formula
  piScale : Bool

namespace Script

def price (s : Script) := s.mass.cost+s.angle.cost

def Matches (s : Script) (a : Pulse) : Prop :=
  s.mass.eval.value = a.axis.probability ∧
  (if s.piScale then s.angle.eval.value * Real.pi else s.angle.eval.value) = a.angle

def sample (s : Script) (b : ℕ) : Digits b where
  mass := ⟨min (toFixed s.mass (bits (b+1))).toNat (2^bits (b+1)),
    Nat.lt_succ_of_le (min_le_right _ _)⟩
  turn := ticks (b+4) (toFixed (angleScript b s.angle s.piScale) (b+4))

variable {s : Script} {a : Pulse} {w : ℕ}

theorem reading (h : s.Matches a) (b : ℕ) :
    ∃ v : Reading b a.angle, toFixed (angleScript b s.angle s.piScale) (b+4) = v.code := by
  rw [← h.2]
  cases s.piScale
  · exact ⟨radian _ _,angle_radian _ _⟩
  · exact ⟨multiple _ _,angle_multiple _ _⟩

theorem sampled (h : s.Matches a) (b : ℕ) :
    ∃ v : Reading b a.angle, s.sample b = pack a v := by
  obtain ⟨v,hv⟩ := reading h b
  refine ⟨v,?_⟩
  simp only [sample,pack,← reduce_code _ _ h.1,Int.toNat_natCast,hv]
  congr 1
  apply Fin.ext
  exact min_eq_left (Nat.le_of_lt_succ (index _ _).isLt)

def budget (b w : ℕ) := w+width (b+4+w)+3*b+24

theorem within (h : s.price ≤ w) (b : ℕ) :
    s.mass.cost+bits (b+1) ≤ budget b w ∧
      (angleScript b s.angle s.piScale).cost+(b+4) ≤ budget b w := by
  unfold price at h
  unfold budget bits
  have ht := angle_cost b s.angle s.piScale
  have hh : width (b+4+s.angle.cost) ≤ width (b+4+w) := by
    unfold width
    gcongr <;> omega
  omega

end Script

end CoulombDynamics.Uniform.Rotation
