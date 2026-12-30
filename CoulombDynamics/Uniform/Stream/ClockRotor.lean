module

public import CoulombDynamics.Uniform.Stream.ClockMarked
public import CoulombDynamics.Uniform.Stream.ClockPacket
public import CoulombDynamics.Uniform.Stream.TaggedIndex
public import CoulombDynamics.Workspace.LabelPhase

/-!
# Exact gate tags for the free rotations on the clock boundary

Only the integer obtained from the two clock registers enters
the phase numerator. The denominator is fixed before the first call.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model Workspace Returns Returns.Streaming
open CoulombDynamics.Frame (DyadicSample physicalPrefactor)

variable {n m g L a z y : ℕ} {P : Parameters} {r : Overhead}

def markedRotation (n g w : ℕ) (hm : 1 ≤ m) (j : ℤ) (hj : j.natAbs ≤ 2^(4*L+24)) :
    Marked (4*Free.axisCost m+(4*L+25)) (rotation n g w (L+7) hm j).code := by
  let ht : Leaf.RationalWord (4*L+24) (gridValue (L+7+(L+7)) j) :=
    ⟨⟨j,2^(L+7+(L+7))⟩,⟨by positivity,hj,Nat.pow_le_pow_right (by decide) (by omega)⟩,
      by simp [Fraction.value,gridValue]⟩
  have hw : m ≤ 2^Nat.clog 2 (2*m+1) :=
    (show m ≤ 2*m+1 by omega).trans (Nat.le_pow_clog (by decide) _)
  let x := Annotated.scanAt (w:=4*Free.axisCost m+(4*L+25)) (r:=Free.axisCost m) (n*3)
    (fun i : Free.Axes n => Code.onWires (Free.wire m g (Fin w) i)
      (centeredSquare (Free.first hm) (gridValue (L+7+(L+7)) j) m))
    (fun _ => by simp [Free.axisCost]) (by simp [Free.Axes])
    (fun _ => ((centeredSquare_labelled (Free.first hm) ht
      (Leaf.RationalWord.nat m hw)).onWires _).mono (by unfold Free.axisCost; omega))
  exact x.compile

theorem rounded_le (hx : z ≤ 2^clockWidth L (L+7) a + 2^clockWidth L (L+7) a) :
    rounded a z ≤ 2^(2*L+10) := by
  have hp := clock_half L (L+7) a
  have hw : 2^clockWidth L (L+7) a = 2^(2*L+9)*2^a := by
    rw [← pow_add,show clockWidth L (L+7) a = 2*L+9+a by unfold clockWidth; omega]
  apply Nat.div_le_of_le_mul
  rw [show 2*L+10 = 2*L+9+1 by omega,pow_succ]
  rw [hw] at hx hp
  nlinarith

theorem magnitudes_le (hz : z ≤ 2^clockWidth L (L+7) a)
    (hy : y ≤ 2^clockWidth L (L+7) a)
    (f : DyadicSample (L+7) (physicalPrefactor P)) :
    let u := magnitudes (L+7) (run L (L+7) a z y) f.code
    u .gap ≤ 2^(4*L+24) ∧ u .half ≤ 2^(4*L+24) := by
  have hf : f.code.toNat ≤ 2^(5+1+(L+7)) := by
    have := sample_code_bound f
      (by rw [abs_of_nonneg (Frame.prefactor_nonnegative P)]; norm_num; exact Frame.prefactor_le P :
        |physicalPrefactor P| ≤ (2:ℝ)^5)
    omega
  have h₀ : run L (L+7) a z y .gap ≤ 2^(2*L+10) :=
    (run_eq hz hy).2.1.le.trans (rounded_le (hz.trans (Nat.le_add_right _ _)))
  have h₁ : run L (L+7) a z y .half ≤ 2^(2*L+10) :=
    (run_eq hz hy).2.2.le.trans (rounded_le (Nat.add_le_add hz hy))
  have h : ∀ i, multipliers (run L (L+7) a z y) f.code i ≤ 2^productBits (L+7) := by
    intro i
    cases i
    · exact hf.trans (Nat.pow_le_pow_right (by decide) (by unfold productBits; omega))
    · exact h₀.trans (Nat.pow_le_pow_right (by decide) (by unfold productBits; omega))
    · exact h₁.trans (Nat.pow_le_pow_right (by decide) (by unfold productBits; omega))
  have hu : 2^(2*L+10)*2^(5+1+(L+7)) ≤ 2^(4*L+24) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simp only [magnitudes,Machine.tick_eq _ h]
  exact ⟨(Nat.mul_le_mul h₀ (Nat.le_trans (Nat.sub_le _ 1) hf)).trans hu,
    (Nat.mul_le_mul h₁ (Nat.le_trans (Nat.sub_le _ 1) hf)).trans hu⟩

end CoulombDynamics.Uniform.Clock
