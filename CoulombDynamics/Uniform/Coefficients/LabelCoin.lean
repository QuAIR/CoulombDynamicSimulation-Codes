module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Uniform.Coefficients.Budget
public import CoulombDynamics.Workspace.LabelPhase
public import CoulombDynamics.Leaf.LabelHadamard

/-!
# Integer formulas for the probabilities in a signal preparation
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Coefficients

open CoulombDynamics.Partition Formula

open Execution Workspace

noncomputable section

variable {w K n : ℕ} {u : Settings} {L : SignalPlan K}

/-- Clip by testing numerator signs and then comparing numerator and
denominator as integers. All values are retained at their original size. -/
def clip (f : Fraction) :=
  if f.num < 0 then Fraction.literal 0
  else if f.den ≤ f.num then Fraction.literal 1 else f

theorem clip_fits {f : Fraction} (h : f.Fits w) : (clip f).Fits w := by
  unfold clip
  split
  · exact Fraction.fits_literal _ (Nat.zero_le _)
  split
  · exact Pulse.Label.oneFits _
  · exact h

theorem clip_value {f : Fraction} (h : 0 < f.den) :
    (clip f).value = min 1 (max 0 f.value) := by
  have h₀ : 0 ≤ f.value ↔ 0 ≤ f.num := by
    rw [Fraction.value,le_div_iff₀ (by positivity),zero_mul]
    norm_cast
  have h₁ : 1 ≤ f.value ↔ f.den ≤ f.num := by
    rw [Fraction.value,le_div_iff₀ (by positivity),one_mul]
    norm_cast
  unfold clip
  split
  next hn =>
    have ht := le_of_not_ge (mt h₀.mp hn.not_ge)
    simp [max_eq_left ht]
  next hn =>
    rw [max_eq_right (h₀.mpr (le_of_not_gt hn))]
    split
    next hd => simp [min_eq_left (h₁.mpr hd)]
    next hd => exact (min_eq_right (le_of_not_ge (mt h₁.mp hd))).symm

def asCoin_labelled {p : Formula} (hc : p.cost ≤ w) :
    Pulse.Label w (asCoin p).pulse :=
  .reflection (clip_fits (p.fits.mono hc)) (clip_value p.fits.1)

def stairs_labelled (d : Fin n → Formula) (h : ∀ i, (d i).cost ≤ w) (m : ℕ) (hm : m ≤ n) :
    Code.Labelled w (stairs d m hm) := by
  induction m with
  | zero => exact .nil
  | succ m ih =>
    rw [stairs]
    apply (ih (by omega)).append
    refine Code.Labelled.cons ?_ .nil
    simp only [Wall.step]
    split <;> exact asCoin_labelled (h _)

def Settings.emit_labelled (hu : u.cost K ≤ w) (hw : 1 ≤ w)
    (D S : Type) [Fintype S] [Address S] (b : Bool) : Code.Labelled w (u.emit D S K b) := by
  let hh := (Leaf.hadamard_labelled S).mono hw
  let ht := stairs_labelled (u.level K) (fun j => (u.cost_level K j).trans hu) (K+1) le_rfl
  let hc := asCoin_labelled ((u.cost_active K).trans hu)
  unfold emit Tag.add
  exact .append (((((hh.onWires _).onWires _).append (ht.onWires _)).onWires _).onWires _)
    (.cons hc .nil)

def prepare_labelled (h : u.agrees L) (hu : u.cost K ≤ w) (hw : 1 ≤ w)
    (D S : Type) [Fintype S] [Address S] (b : Bool) :
    Code.Labelled w (L.prepare D S b) := by
  exact (Settings.emit_labelled hu hw D S b).cast (Settings.emit_eq h D S b)

end

end CoulombDynamics.Uniform.Coefficients
