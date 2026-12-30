module

public import CoulombDynamics.Workspace.Angles

/-!
# Variable rotations from unsigned and signed words
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace

open Execution Function.Embedding

variable {w : ℕ}

def wordPhase (w : ℕ) (t : ℝ) : Code (Fin w) :=
  sweep fun i => [.one i (phasePulse (t*2^i.val))]

@[simp] theorem length_wordPhase (w : ℕ) (t : ℝ) : (wordPhase w t).length = w := by
  simp [wordPhase, length_sweep]

theorem phases_wordPhase (x : Word w) (t : ℝ) :
    Phases (wordPhase w t) x (t * value x) := by
  have h := Phases.sweep (fun i : Fin w => single_angle i (t*2^i.val) x)
  unfold wordPhase
  convert h using 1
  rw [value_eq_sum, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

def polar (j : Fin w) (t : ℝ) : Code (Signed w) :=
  [.two (.inr j) (.inl ()) (by simp) 0 (phasePulse t)] ++
  [.two (.inr j) (.inl ()) (by simp) 1 (phasePulse (-t))]

theorem phases_polar (x : Bits (Signed w)) (j : Fin w) (t : ℝ) :
    Phases (polar j t) x ((if sign x = 1 then -t else t) * (magnitude x j).val) := by
  have h := (controlled_angle (.inr j) (.inl ()) (by simp) 0 t x).append
    (controlled_angle (.inr j) (.inl ()) (by simp) 1 (-t) x)
  unfold polar
  convert h using 1
  unfold sign magnitude
  generalize x (.inl ()) = b
  fin_cases b <;> simp

def signedPhase (w : ℕ) (t : ℝ) : Code (Signed w) :=
  sweep fun i => polar i (t*2^i.val)

@[simp] theorem length_signedPhase (w : ℕ) (t : ℝ) :
    (signedPhase w t).length = 2*w := by
  simp [signedPhase, length_sweep, polar, Nat.mul_comm]

theorem phases_signedPhase (x : Bits (Signed w)) (t : ℝ) :
    Phases (signedPhase w t) x (t * signedValue x) := by
  have h := Phases.sweep (fun i : Fin w => phases_polar x i (t*2^i.val))
  unfold signedPhase
  convert h using 1
  rw [signedValue, polarity]
  by_cases hs : sign x = 1
  · simp only [hs, ite_true, Int.cast_neg, Int.cast_natCast]
    simp only [value_eq_sum, Nat.cast_sum, mul_neg,
      Finset.mul_sum, Finset.sum_neg_distrib, neg_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  · simp only [hs, ite_false, Int.cast_natCast]
    simp only [value_eq_sum, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring

namespace Network

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

def blockOutput (p : Network I O) : O ↪ (I ⊕ O ⊕ p.Mem) := inl.trans inr

/-- Evaluate a phase function on the output, then reverse the network.
Every intermediate wire and the computed word are reset on each column. -/
def kick (p : Network I O) (q : Code O) : Code (I ⊕ O ⊕ p.Mem) :=
  p.body ++ Code.onWires p.blockOutput q ++ Code.inverse p.body

@[simp] theorem length_kick (p : Network I O) (q : Code O) :
    (p.kick q).length = 2*p.cost + q.length := by
  simp only [kick, cost, List.length_append, Code.length_onWires, Code.length_inverse]
  omega

theorem kick_phases (p : Network I O) {q : Code O} {x : Bits I} {t : ℝ}
    (h : Phases q (p.run x) t) : Phases (p.kick q) (Sum.elim x 0) t := by
  obtain ⟨g,hg⟩ := p.correct x
  have he : (0 : Bits (O ⊕ p.Mem)) = Sum.elim (0 : Bits O) (0 : Bits p.Mem) := by
    funext j
    cases j <;> rfl
  rw [he]
  apply Phases.compute (y:=triple x (p.run x) g) hg
  apply Phases.onWires
  exact h

theorem kick_signed (p : Network I (Signed w)) (x : Bits I) (t : ℝ) :
    Phases (p.kick (signedPhase w t)) (Sum.elim x 0) (t * signedValue (p.run x)) :=
  p.kick_phases (phases_signedPhase _ _)

theorem kick_unsigned (p : Network I (Fin w)) (x : Bits I) (t : ℝ) :
    Phases (p.kick (wordPhase w t)) (Sum.elim x 0) (t * value (p.run x)) :=
  p.kick_phases (phases_wordPhase _ _)

end Network

end CoulombDynamics.Workspace
